import Lean
/-!
Motor de formalização sobre o estado de prova do Lean (24/12/2026).

Para cada alvo `T` (nome de constante do FINAL_ROOT):
1. alvo exato: `T` com as definições ATK/MCore desdobradas na cabeça;
2. reescritas: teoremas do ambiente `G ↔ T`, `T ↔ G` ou `H₁ → … → G → T` (grafo M-Core);
3. decomposição: `∧`/`↔` viram dois goals, `∀`/`→` viram `intro`; o que sobra são folhas;
4. certificado de redução: teorema `L₁ → … → Lₙ → T` aceito pelo kernel (`addDecl`);
5. candidatos por folha: premissas do grafo (Jaccard de constantes), táticas, busca de `¬L`;
6. validador: só o kernel; axiomas coletados por varredura própria.
-/
open Lean Meta Elab Term Tactic Command

namespace MotorGoals

def ehLocal (n : Name) : Bool :=
  let r := n.getRoot
  r == `ATK || r == `MCore

/-- Desdobra a cabeça enquanto ela for uma definição ATK/MCore. -/
partial def desdobrarCabeca (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta
  if fuel == 0 then return e
  match e.getAppFn with
  | .const n _ =>
    if ehLocal n then
      match ← unfoldDefinition? e with
      | some e' => desdobrarCabeca e' (fuel - 1)
      | none => return e
    else return e
  | _ => return e

/-- Decomposição estrutural. Devolve as folhas (mvars) em ordem determinística. -/
partial def decompor (g : MVarId) (prof : Nat) : MetaM (List MVarId) := g.withContext do
  if prof == 0 then return [g]
  let t ← desdobrarCabeca (← g.getType)
  let g ← g.replaceTargetDefEq t
  match t with
  | .forallE .. =>
    let (_, g') ← g.intro1
    decompor g' (prof - 1)
  | _ =>
    if t.isAppOfArity ``And 2 then
      let gs ← g.apply (mkConst ``And.intro [])
      gs.foldlM (fun acc h => return acc ++ (← decompor h (prof - 1))) []
    else if t.isAppOfArity ``Iff 2 then
      let gs ← g.apply (mkConst ``Iff.intro [])
      gs.foldlM (fun acc h => return acc ++ (← decompor h (prof - 1))) []
    else return [g]

/-- Enunciado fechado da folha: `∀ contexto, alvo`. -/
def fecharFolha (m : MVarId) : MetaM Expr := m.withContext do
  let fvs := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.toExpr
  instantiateMVars (← mkForallFVars fvs (← instantiateMVars (← m.getType)))

def fvarsDaFolha (m : MVarId) : MetaM (Array Expr) := m.withContext do
  return (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.toExpr

/-- Uma reescrita: `none` = o próprio alvo; `some thm` = aplicar `thm` (já orientado para `→ T`). -/
structure Reescrita where
  nome : String
  termo : Option Expr
  classe : Nat := 0
  deriving Inhabited

/-- Passo de redução: aplica a reescrita e decompõe cada goal resultante. -/
def reduzir (T : Expr) (r : Reescrita) (prof : Nat) : MetaM (MVarId × List MVarId) := do
  let root ← mkFreshExprMVar T
  let gs ← match r.termo with
    | none => pure [root.mvarId!]
    | some thm => root.mvarId!.apply thm
  let folhas ← gs.foldlM (fun acc g => return acc ++ (← decompor g prof)) []
  return (root.mvarId!, folhas)

/-! ## Varredura própria de axiomas -/

partial def axiomasDe (n : Name) : StateT NameSet MetaM (Array Name) := do
  let rec go (n : Name) : StateT (NameSet × Array Name) MetaM Unit := do
    if (← get).1.contains n then return
    modify fun (s, a) => (s.insert n, a)
    let some ci := (← getEnv).find? n | return
    match ci with
    | .axiomInfo _ => modify fun (s, a) => (s, a.push n)
    | _ =>
      let cs := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants) |>.getD #[])
      for c in cs do go c
  let (_, (_, ax)) ← (go n).run ({}, #[])
  return ax

def axiomasPadrao : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Raízes de módulo aceitas numa prova: Lean, Mathlib e dependências, e o próprio ATK/MCore.
Qualquer outra (por exemplo o pacote externo `GRH`) torna a prova externa e ela é recusada. -/
def raizesInternas : List Name := [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets,
  `Plausible, `ImportGraph, `LeanSearchClient, `ATK, `MCore]

partial def modulosExternos (n : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let rec go (n : Name) : StateT (NameSet × Array Name) MetaM Unit := do
    if (← get).1.contains n then return
    modify fun (s, a) => (s.insert n, a)
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if !raizesInternas.contains m.getRoot then modify fun (s, a) => (s, a.push m)
    let some ci := env.find? n | return
    let cs := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants) |>.getD #[])
    for c in cs do go c
  let (_, (_, ms)) ← (go n).run ({}, #[])
  return ms

/-- Adiciona um teorema ao ambiente (o kernel verifica) e devolve os axiomas usados. -/
def kernelAceita (nome : Name) (tipo valor : Expr) : MetaM (Except String (Array Name)) := do
  try
    let tipo ← instantiateMVars tipo
    let valor ← instantiateMVars valor
    if valor.hasMVar || tipo.hasMVar then
      return .error s!"metavariável residual: tipo {tipo.hasExprMVar}/{tipo.hasLevelMVar} valor {valor.hasExprMVar}/{valor.hasLevelMVar} {(← ppExpr valor).pretty.take 300}"
    if valor.hasSorry then return .error "sorry"
    addDecl (.thmDecl { name := nome, levelParams := [], type := tipo, value := valor })
    let ext ← modulosExternos nome
    if !ext.isEmpty then return .error s!"prova externa recusada: {ext}"
    let (ax, _) ← (axiomasDe nome).run {}
    return .ok ax
  catch e => return .error (← e.toMessageData.toString)

end MotorGoals

namespace MotorGoals

/-! ## Candidatos -/

def parseTac (s : String) : TermElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `tactic s!"({s})" with
  | .ok stx => return stx
  | .error e => throwError "parse {s}: {e}"

/-- Roda uma tática num goal fechado `L` com orçamento de heartbeats (milhares). -/
def tentar (L : Expr) (tac : String) (hb : Nat) : TermElabM (Option Expr) := do
  let msgs ← Core.getMessageLog
  Core.resetMessageLog
  let res ← tryCatchRuntimeEx (do
      let stx ← parseTac tac
      withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 * 1000 }) do
        let m ← mkFreshExprMVar L
        Term.withoutErrToSorry <| Term.runTactic m.mvarId! stx .term
        let v ← instantiateMVars m
        if v.hasSorry || v.hasMVar then return none
        if (← Core.getMessageLog).hasErrors then return none
        return some v)
    (fun _ => return none)
  modifyThe Core.State fun st => { st with messages := msgs }
  return res

def cheap : List String :=
  ["intros; trivial", "intros; rfl", "intros; decide", "intros; assumption", "intros; simp",
   "intros; norm_num", "intros; omega", "intros; positivity", "intros; linarith", "intros; tauto",
   "intros; simp_all", "intros; aesop", "intros; nlinarith", "constructor"]

def caros : List String := ["exact?", "intros; exact?"]

def negacao : List String :=
  ["decide", "norm_num", "simp", "push_neg; aesop", "push_neg; norm_num", "simp_all", "tauto"]

/-- Constantes "informativas" de um termo (sem as onipresentes). -/
def consts (e : Expr) : NameSet :=
  let ruido : List Name := [``Eq, ``Iff, ``And, ``Or, ``Not, ``True, ``False, ``Exists, ``LE.le, ``LT.lt,
    ``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HPow.hPow, ``OfNat.ofNat, ``instOfNatNat,
    `Nat, `Real, `Complex, `Int, ``Neg.neg, ``Ne]
  e.getUsedConstants.foldl (init := {}) fun s c =>
    if ruido.contains c || c.isInternal then s else s.insert c

def jaccard (a b : NameSet) : Float :=
  let i := a.foldl (fun k c => if b.contains c then k + 1 else k) 0
  let u := a.size + b.size - i
  if u == 0 then 0 else i.toFloat / u.toFloat

/-- Seleção de premissas no grafo M-Core: teoremas ATK/MCore por Jaccard de constantes. -/
def premissas (L : Expr) (k : Nat) (excluir : NameSet) : MetaM (Array (Name × Float)) := do
  let cl := consts L
  if cl.isEmpty then return #[]
  let mut acc : Array (Name × Float) := #[]
  for (n, ci) in (← getEnv).constants.toList do
    if !ehLocal n || n.isInternal || excluir.contains n then continue
    match ci with
    | .thmInfo t =>
      let j := jaccard cl (consts t.type)
      if j > 0.2 then acc := acc.push (n, j)
    | _ => pure ()
  let ord := acc.qsort (fun a b => a.2 > b.2)
  return ord.extract 0 k

end MotorGoals

namespace MotorGoals


/-! ## Subdivisão por casos já fechados (passo `have`/`by_cases`)

Folha `L = ∀ xs, Q`. Para cada teorema `T : … → C → Q'` do grafo cuja conclusão casa com `Q` e cujas
hipóteses, fora uma condição `C`, saem do contexto, a folha cai para `∀ xs, ¬ C → Q`. Juntando todos os
`T` aplicáveis, o resíduo é `∀ xs, ¬ C₁ → … → ¬ Cₘ → Q`: a parte que nenhum teorema do kernel cobre. -/

structure Corte where
  thm : Name
  cond : Expr      -- C, sob os xs da folha
  prova : Expr     -- C → Q, sob os xs
  deriving Inhabited

def cortesPara (xs : Array Expr) (Q : Expr) (proibidos : List Name) (maxT : Nat := 400) : MetaM (Array Corte) := do
  let some hQ := Q.getAppFn.constName? | return #[]
  if [``Eq, ``LE.le, ``LT.lt, ``Ne, ``Not, ``And, ``Or, ``Iff, ``True, ``False].contains hQ then return #[]
  let mut out : Array Corte := #[]
  let mut vistos := 0
  for (n, ci) in (← getEnv).constants.toList do
    if vistos ≥ maxT then break
    if !ehLocal n || n.isInternal then continue
    let .thmInfo t := ci | continue
    let concl := (← forallTelescope t.type fun _ b => pure b).getAppFn.constName?
    if concl != some hQ then continue
    if proibidos.any (t.type.getUsedConstants.contains ·) then continue
    vistos := vistos + 1
    let r ← tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context
        (fun c => { c with maxHeartbeats := 10 * 1000 * 1000 }) <| withNewMCtxDepth do
      let c ← mkConstWithFreshMVarLevels n
      let (ms, bis, b) ← forallMetaTelescope (← inferType c)
      unless ← isDefEq b Q do return none
      let mut conds : Array Expr := #[]
      let mut condMs : Array Expr := #[]
      for (m, bi) in ms.zip bis do
        if (← instantiateMVars m).isMVar then
          let ty ← instantiateMVars (← inferType m)
          if bi.isInstImplicit then
            try m.mvarId!.assign (← synthInstance ty) catch _ => return none
          else if ← isProp ty then
            -- tenta pela hipótese da folha
            let mut ok := false
            for x in xs do
              if !ok && (← isDefEq (← inferType x) ty) then m.mvarId!.assign x; ok := true
            if !ok then conds := conds.push ty; condMs := condMs.push m
          else return none
      if conds.size != 1 then return none
      let C ← instantiateMVars conds[0]!
      if C.hasMVar then return none
      let mut param := false
      for x in xs do
        if !(← isProp (← inferType x)) && C.containsFVar x.fvarId! then param := true
      if !param then return none
      let pf ← withLocalDeclD `hc C fun hc => do
        condMs[0]!.mvarId!.assign hc
        let v ← instantiateMVars (mkAppN c ms)
        if v.hasMVar then return none
        return some (← mkLambdaFVars #[hc] v)
      return pf.map fun pf => (C, pf))
      (fun _ => pure none)
    if let some (C, pf) := r then
      if !(← out.anyM fun k => isDefEq k.cond C) then
        out := out.push ⟨n, C, pf⟩
  return out

/-- Devolve `(R, prova de R → L, teoremas usados)`. -/
def subdividir (L : Expr) (proibidos : List Name) : MetaM (Option (Expr × Expr × Array Name)) := do
  forallTelescope L fun xs Q => do
    let cs ← cortesPara xs Q proibidos
    if cs.isEmpty then return none
    -- R := ∀ xs, ¬C₁ → … → ¬Cₘ → Q
    let negs ← cs.mapM fun k => mkAppM ``Not #[k.cond]
    let R ← mkForallFVars xs (← negs.foldrM (fun nc acc => mkArrow nc acc) Q)
    let pf ← withLocalDeclD `hR R fun hR => do
      -- prova de Q sob xs por casos aninhados
      let rec go (i : Nat) (acc : Array Expr) : MetaM Expr := do
        if h : i < cs.size then
          let k := cs[i]
          let q := Q
          let pos := k.prova
          let neg ← withLocalDeclD `hn (← mkAppM ``Not #[k.cond]) fun hn => do
            mkLambdaFVars #[hn] (← go (i + 1) (acc.push hn))
          mkAppOptM ``Classical.byCases #[k.cond, q, pos, neg]
        else
          return mkAppN (mkAppN hR xs) acc
      let body ← go 0 #[]
      mkLambdaFVars #[hR] (← mkLambdaFVars xs body)
    return some (R, pf, cs.map (·.thm))

structure Cfg where
  prof : Nat := 12
  hbBarato : Nat := 20
  hbCaro : Nat := 80
  maxReesc : Nat := 40
  kPrem : Nat := 6

def pp (e : Expr) : MetaM String := do
  let s := toString (← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.proofs false) (ppExpr e))
  return s

def ppCurto (e : Expr) : MetaM String := do
  let s ← pp e
  return if s.length > 1200 then (s.take 1200).toString ++ " …" else s

/-- Cadeia de cabeças do alvo: `n`, e as constantes que aparecem na cabeça ao desdobrar (até 4 passos). -/
partial def cabecas (n : Name) : MetaM (List Name) := do
  let rec go (n : Name) (k : Nat) (acc : List Name) : MetaM (List Name) := do
    if k == 0 || acc.contains n then return acc
    let acc := acc ++ [n]
    if !ehLocal n then return acc
    let some (.defnInfo d) := (← getEnv).find? n | return acc
    let b ← lambdaTelescope d.value fun _ b => forallTelescope b fun _ b => pure b
    match b.getAppFn.constName? with
    | some m => if m == ``Not || m == ``And || m == ``Iff || m == ``Exists || m == ``Nonempty then return acc
                else go m (k - 1) acc
    | none => return acc
  go n 4 []

/-- Orienta um teorema para `… → T`. -/
def orientar (thm : Name) (heads : List Name) : MetaM (Option (Expr × Nat × Nat)) := do
  let ci ← getConstInfo thm
  let c ← mkConstWithFreshMVarLevels thm
  let usa (e : Expr) : Bool := heads.any fun h => e.getUsedConstants.contains h
  forallTelescope ci.type fun xs body => do
    let cab (e : Expr) : Bool := match e.getAppFn.constName? with | some m => heads.contains m | none => false
    let nh ← xs.foldlM (fun k x => do return if (← x.fvarId!.getBinderInfo).isExplicit then k + 1 else k) 0
    if body.isAppOfArity ``Iff 2 then
      let a := body.appFn!.appArg!; let b := body.appArg!
      if cab b && !usa a then
        return some (← mkLambdaFVars xs (← mkAppM ``Iff.mp #[mkAppN c xs]), nh, 0)
      else if cab a && !usa b then
        return some (← mkLambdaFVars xs (← mkAppM ``Iff.mpr #[mkAppN c xs]), nh, 0)
      else return none
    else if cab body then
      for x in xs do
        if usa (← inferType x) then return none
      return some (c, nh, 1)
    else return none

def reescritas (alvo : Name) (cfg : Cfg) : MetaM (Array (Name × Expr × Nat)) := do
  let heads ← cabecas alvo
  let mut acc : Array (Name × (Expr × Nat) × Nat) := #[]
  for (n, ci) in (← getEnv).constants.toList do
    if !ehLocal n || n.isInternal || n == alvo then continue
    let .thmInfo t := ci | continue
    let used := t.type.getUsedConstants
    if !heads.any (used.contains ·) then continue
    try
      if let some (e, nh, cl) ← orientar n heads then
        acc := acc.push (n, (e, cl), cl * 10000000 + nh * 100000 + t.type.approxDepth.toNat * 1000 + used.size)
    catch _ => pure ()
  let ord := acc.qsort (fun a b => a.2.2 < b.2.2 || (a.2.2 == b.2.2 && toString a.1 < toString b.1))
  return (ord.extract 0 cfg.maxReesc).map fun (n, (e, cl), _) => (n, e, cl)

end MotorGoals

namespace MotorGoals

def padrao (ax : Array Name) : Bool := ax.all (axiomasPadrao.contains ·)

structure Fechamento where
  tatica : String
  axiomas : Array Name
  lado : String   -- "prova" ou "refutacao"
  deriving Inhabited

/-- Tenta fechar `L` (prova) com a lista de táticas; o kernel decide. -/
def fechar (L : Expr) (tacs : List String) (hb : Nat) (tag : String) (lado := "prova") :
    TermElabM (Option Fechamento) := do
  unless ← isProp L do return none
  let mut k := 0
  for t in tacs do
    k := k + 1
    if let some v ← tentar L t hb then
      let nome := Name.mkSimple s!"motor_{tag}_{lado}_{k}"
      match ← kernelAceita (`MotorGoals ++ nome) L v with
      | .ok ax => if padrao ax then return some ⟨t, ax, lado⟩
      | .error _ => pure ()
  return none

def jsonF : Option Fechamento → Json
  | none => Json.null
  | some f => Json.mkObj [("tatica", toJson f.tatica), ("lado", toJson f.lado),
      ("axiomas", toJson (f.axiomas.map toString))]

def estadoAberto (L : Expr) : MetaM String := do
  unless ← isProp L do return "PARAMETER_UNRESOLVED"
  let b ← forallTelescope L fun _ body => pure body
  let b ← desdobrarCabeca b
  if b.isAppOf ``Nonempty || b.isAppOf ``Exists then return "WITNESS_REQUIRED"
  return "PROOF_REQUIRED"

/-- Reelabora o texto da folha e confere `isDefEq` com o enunciado interno. -/
def reelabora (s : String) (L : Expr) : TermElabM Bool := do
  try
    match Parser.runParserCategory (← getEnv) `term s with
    | .error _ => return false
    | .ok stx =>
      let msgs ← Core.getMessageLog
      let e ← Term.withoutErrToSorry do
        let e ← Term.elabTerm stx (some (mkSort Level.zero))
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      modifyThe Core.State fun st => { st with messages := msgs }
      if e.hasMVar || e.hasSorry then return false
      withTransparency .default (isDefEq e L)
  catch _ => return false

structure Avaliada where
  nome : String
  folhas : Array Expr
  fech : Array (Option Fechamento)
  abertas : Nat
  tamanho : Nat
  classe : Nat   -- 0 = identidade ou ↔ (equivalente), 1 = implicação (folha mais forte)
  deriving Inhabited

def tamanho (e : Expr) : Nat := e.approxDepth.toNat + (e.getUsedConstants.size)

/-- Tamanho depois de desdobrar todas as definições ATK/MCore (mede a força real da folha). -/
def tamanhoProfundo (e : Expr) : MetaM Nat := do
  let e' ← tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20 * 1000 * 1000 }) do
      Meta.transform e (pre := fun x => do
        let some n := x.getAppFn.constName? | return .continue
        let some (.defnInfo _) := (← getEnv).find? n | return .continue
        unless ehLocal n || (← isProp x) do return .continue
        let some y ← unfoldDefinition? x | return .continue
        return .visit y.headBeta))
    (fun _ => pure e)
  -- cabeça opaca (estrutura/indutivo): mede pelos campos do construtor
  let extra ← forallTelescope e' fun _ b => do
    let some n := b.getAppFn.constName? | return 0
    let some (.inductInfo iv) := (← getEnv).find? n | return 0
    if !ehLocal n then return 0
    let mut m := 0
    for c in iv.ctors do
      if let some ci := (← getEnv).find? c then m := max m (tamanho ci.type)
    return m
  -- constantes ATK/MCore opacas (estruturas/indutivos) que sobram: a folha não está em termos da Mathlib
  let env ← getEnv
  let opacas := e'.getUsedConstants.filter fun c => ehLocal c &&
    match env.find? c with | some (.inductInfo _) => true | some (.axiomInfo _) => true | some (.opaqueInfo _) => true | _ => false
  return tamanho e' + extra + 200 * opacas.size

def triagem : List String := ["intros; trivial", "intros; rfl", "intros; assumption", "intros; decide",
  "intros; simp", "intros; norm_num", "exact?", "intros; exact?"]

/-- Certificado de redução: `L₁ → … → Lₙ → ∀ xs, goal`, aceito pelo kernel. -/
def certificar (xs : Array Expr) (goal : Expr) (r : Reescrita) (Ls : Array Expr) (cfg : Cfg)
    (nome : Name) : TermElabM Json := do
  try
    let decls := Ls.mapIdx fun i L => (Name.mkSimple s!"h{i}", fun (_ : Array Expr) => pure L)
    withLocalDeclsD decls fun hs => do
      let (root, folhas) ← reduzir goal r cfg.prof
      if folhas.length != hs.size then throwError "replay divergente"
      let hsSet := hs.foldl (fun s h => s.insert h.fvarId!) ({} : FVarIdSet)
      for (m, h) in folhas.zip hs.toList do
        m.withContext do
          let fvs := (← fvarsDaFolha m).filter fun f => !hsSet.contains f.fvarId!
          let val := mkAppN h fvs
          unless ← isDefEq (← inferType val) (← m.getType) do throwError "folha não casa"
          m.assign val
      let v ← instantiateMVars (mkMVar root)
      let v ← mkLambdaFVars hs (← mkLambdaFVars xs v)
      let t ← mkForallFVars hs (← mkForallFVars xs goal)
      match ← kernelAceita nome t v with
      | .ok ax => return Json.mkObj [("teorema", toJson (toString nome)), ("aceito", toJson (padrao ax)),
          ("axiomas", toJson (ax.map toString))]
      | .error e => return Json.mkObj [("aceito", toJson false), ("erro", toJson e)]
  catch e => return Json.mkObj [("aceito", toJson false), ("erro", toJson (← e.toMessageData.toString))]

def processar (n : Name) (idx : Nat) (cfg : Cfg) : TermElabM Json := do
  let ci ← getConstInfo n
  let c := Lean.mkConst n (ci.levelParams.map fun _ => Level.zero)
  let ty ← inferType c
  forallTelescope ty fun xs _ => do
    let base := mkAppN c xs
    let ehProp ← isProp base
    let goal ← if ehProp then pure base else mkAppM ``Nonempty #[base]
    let goalF ← mkForallFVars xs goal
    let exato ← mkForallFVars xs (← desdobrarCabeca goal)
    -- reescritas pelo grafo M-Core
    let rs : Array Reescrita := #[⟨"identidade", none, 0⟩] ++
      (← reescritas n cfg).map fun (a, b, cl) => ⟨toString a, some b, cl⟩
    let mut avs : Array Avaliada := #[]
    let mut cache : Std.HashMap String (Option Fechamento) := {}
    let mut ri := 0
    for r in rs do
      ri := ri + 1
      let some (_, folhas) ← (tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 200 * 1000 * 1000 }) do pure (some (← reduzir goal r cfg.prof))) (fun _ => pure none)) | continue
      let Ls ← folhas.toArray.mapM (fun m => (fecharFolha m : MetaM Expr))
      let mut fs := #[]
      let mut j := 0
      for L in Ls do
        j := j + 1
        let key ← pp L
        let f ← match cache.get? key with
          | some f => pure f
          | none => fechar L triagem cfg.hbBarato s!"{idx}_{ri}_{j}_t"
        cache := cache.insert key f
        fs := fs.push f
      let ab := (fs.filter (·.isNone)).size
      let mut tam := 0
      for (L, f) in Ls.zip fs do
        if f.isNone then tam := tam + (← tamanhoProfundo L)
      avs := avs.push ⟨r.nome, Ls, fs, ab, tam, r.classe⟩
    -- ordem: menos folhas abertas, depois menor tamanho
    let avsO := avs.qsort fun a b => (a.abertas == 0 && b.abertas != 0) || ((a.abertas == 0) == (b.abertas == 0) && (a.classe < b.classe || (a.classe == b.classe && (a.abertas < b.abertas || (a.abertas == b.abertas && a.tamanho < b.tamanho)))))
    -- busca cara nas 3 melhores
    let mut avsCaras : Array Avaliada := #[]
    let mut k := 0
    for a in avsO.extract 0 3 do
      k := k + 1
      let mut fs := a.fech
      for i in [0:a.folhas.size] do
        if fs[i]!.isSome then continue
        let L := a.folhas[i]!
        let key ← pp L
        let f ← match cache.get? (key ++ "#caro") with
          | some f => pure f
          | none => do
            let prem ← premissas L cfg.kPrem (NameSet.empty.insert n)
            let tp := prem.toList.flatMap fun (p, _) =>
              [s!"intros; exact {p}", s!"intros; apply {p} <;> assumption", s!"intros; simp [{p}]"]
            let f ← fechar L (cheap ++ tp ++ caros) cfg.hbCaro s!"{idx}_c{k}_{i}"
            match f with
            | some f => pure (some f)
            | none => fechar (mkNot L) negacao cfg.hbBarato s!"{idx}_c{k}_{i}" "refutacao"
        cache := cache.insert (key ++ "#caro") f
        fs := fs.set! i f
      let ab := (fs.filter (·.isNone)).size
      let mut tam := 0
      for (L, f) in a.folhas.zip fs do
        if f.isNone then tam := tam + (← tamanhoProfundo L)
      avsCaras := avsCaras.push { a with fech := fs, abertas := ab, tamanho := tam }
    let avsC := avsCaras.qsort fun a b => (a.abertas == 0 && b.abertas != 0) || ((a.abertas == 0) == (b.abertas == 0) && (a.classe < b.classe || (a.classe == b.classe && (a.abertas < b.abertas || (a.abertas == b.abertas && a.tamanho < b.tamanho)))))
    let melhor := avsC[0]!
    let rMelhor := (rs.find? (·.nome == melhor.nome)).get!
    let cert ← certificar xs goal rMelhor melhor.folhas cfg (`MotorGoals ++ Name.mkSimple s!"reducao_{idx}")
    let heads ← cabecas n
    let mut folhasJ := #[]
    let mut abertasFinal := 0
    let mut fi := 0
    for (L, f) in melhor.folhas.zip melhor.fech do
      fi := fi + 1
      let s ← pp L
      let re ← reelabora s L
      -- subdivisão por casos já cobertos pelo kernel
      let mut subJ := Json.null
      let mut fRes : Option Fechamento := none
      if f.isNone then
        let sd ← tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context
          (fun c => { c with maxHeartbeats := 400 * 1000 * 1000 }) (subdividir L heads)) (fun _ => pure none)
        if let some (R, pf, ts) := sd then
          let tR ← mkArrow R L
          let nomeS := `MotorGoals ++ Name.mkSimple s!"subdivisao_{idx}_{fi}"
          match ← kernelAceita nomeS tR pf with
          | .ok ax =>
            if padrao ax then
              fRes ← fechar R (triagem ++ cheap ++ caros) cfg.hbCaro s!"{idx}_s{fi}"
              subJ := Json.mkObj [("teoremas_que_cobrem", toJson (ts.map toString)),
                ("residuo_lean", toJson (← pp R)), ("tamanho_residuo", toJson (← tamanhoProfundo R)),
                ("certificado_residuo_implica_folha", toJson (toString nomeS)), ("axiomas", toJson (ax.map toString)),
                ("residuo_fechado", jsonF fRes)]
          | .error e => subJ := Json.mkObj [("erro_kernel", toJson e)]
      let fEf := f.orElse fun _ => fRes
      let estLocal ← match fEf with
        | some f => pure (if f.lado == "prova" then "CLOSED_MATH" else "REFUTED")
        | none => estadoAberto L
      if fEf.isNone then abertasFinal := abertasFinal + 1
      folhasJ := folhasJ.push (Json.mkObj [("enunciado_lean", toJson s), ("texto_reelabora", toJson re),
        ("estado_local", toJson estLocal), ("fechamento", jsonF f), ("subdivisao", subJ),
        ("tamanho", toJson (← tamanhoProfundo L))])
    -- linha de base: busca comum no alvo inteiro, mesmo repertório
    let baseP ← fechar goalF (cheap ++ caros) cfg.hbCaro s!"{idx}_base"
    let baseN ← if baseP.isSome then pure none else
      fechar (mkNot goalF) negacao cfg.hbBarato s!"{idx}_base" "refutacao"
    let resumo ← avsO.mapM fun a => return Json.mkObj [("reescrita", toJson a.nome),
      ("folhas", toJson a.folhas.size), ("abertas_triagem", toJson a.abertas), ("tamanho_aberto", toJson a.tamanho)]
    return Json.mkObj [
      ("nome_lean", toJson (toString n)),
      ("tipo_do_alvo", toJson (if ehProp then "Prop" else "Nonempty (tipo de dados)")),
      ("alvo_exato", toJson (← ppCurto exato)),
      ("reescritas_avaliadas", Json.arr resumo),
      ("melhor_reescrita", toJson melhor.nome),
      ("classe_da_reducao", toJson (if melhor.classe == 0 then "equivalente" else "suficiente")),
      ("certificado_reducao", cert),
      ("folhas", Json.arr folhasJ),
      ("folhas_abertas", toJson abertasFinal),
      ("folhas_fechadas", toJson (melhor.folhas.size - abertasFinal)),
      ("base_alvo_inteiro", Json.mkObj [("prova", jsonF baseP), ("refutacao", jsonF baseN)])]

elab "#motor_goals " ent:str sai:str : command => do
  let linhas := (← IO.FS.readFile ent.getString).splitOn "\n" |>.filter (· ≠ "")
  let mut out := #[]
  let mut i := 0
  for l in linhas do
    i := i + 1
    let n := l.trimAscii.toString.toName
    let t0 ← IO.monoMsNow
    let j ← liftTermElabM do
      tryCatchRuntimeEx
        (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 3000 * 1000 * 1000 }) do
          processar n i {})
        (fun e => return Json.mkObj [("nome_lean", toJson l), ("erro", toJson (← e.toMessageData.toString))])
    let t1 ← IO.monoMsNow
    out := out.push (j.setObjVal! "ms" (toJson (t1 - t0)))
    IO.FS.writeFile sai.getString (Json.arr out).pretty
    IO.println s!"[{i}/{linhas.length}] {l} {t1 - t0} ms"

end MotorGoals
