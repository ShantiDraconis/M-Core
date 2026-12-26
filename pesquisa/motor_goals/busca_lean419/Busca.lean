import Lean
open Lean Meta Elab Command

namespace Busca

def raizes : IO (List Name) := do
  let s ← IO.getEnv "BUSCA_RAIZES"
  return (s.getD "MCore").splitOn "," |>.map String.toName

def ppS (e : Expr) : MetaM String := do
  let s := toString (← ppExpr e)
  return if s.length > 600 then s.take 600 ++ " …" else s

/-- teoremas candidatos: constantes das raízes locais, teoremas. -/
def candidatos (rs : List Name) : MetaM (Array Name) := do
  let mut acc := #[]
  for (n, ci) in (← getEnv).constants.toList do
    if n.isInternal then continue
    if !rs.contains n.getRoot then continue
    match ci with
    | .thmInfo _ => acc := acc.push n
    | _ => pure ()
  return acc

partial def fechar (T : Expr) (cands : Array Name) (prof : Nat) (excl : Name) : MetaM (Option (Expr × Name)) := do
  for c in cands do
    if c == excl then continue
    let r ← tryCatchRuntimeEx (observing? <| withCurrHeartbeats <| withTheReader Core.Context (fun x => { x with maxHeartbeats := 5000000 }) <| withNewMCtxDepth (allowLevelAssignments := true) do
      let k ← mkConstWithFreshMVarLevels c
      let (ms, bis, concl) ← forallMetaTelescopeReducing (← inferType k)
      let concl ← whnfR concl
      let mut viaIff : Option (Bool × Expr) := none
      unless ← isDefEq concl T do
        match concl.iff? with
        | some (a, b) =>
          if prof > 0 && (← isDefEq b T) then viaIff := some (true, a)
          else if prof > 0 && (← isDefEq a T) then viaIff := some (false, b)
          else throwError "nao"
        | none => throwError "nao"
      for m in ms, bi in bis do
        let m' ← instantiateMVars m
        if m'.isMVar then
          let ty ← instantiateMVars (← inferType m')
          if bi.isInstImplicit then
            let some v ← synthInstance? ty | throwError "inst"
            m'.mvarId!.assign v
          else if (← isProp ty) && prof > 0 && !ty.hasExprMVar then
            match ← fechar ty cands (prof - 1) excl with
            | some (v, _) => m'.mvarId!.assign v
            | none => throwError "premissa"
          else throwError "aberto"
      let mut v ← instantiateMVars (mkAppN k ms)
      if let some (dir, outro) := viaIff then
        let outro ← instantiateMVars outro
        if outro.hasExprMVar then throwError "mvar"
        match ← fechar outro cands (prof - 1) excl with
        | some (pa, _) => v ← if dir then mkAppM ``Iff.mpr #[v, pa] else mkAppM ``Iff.mp #[v, pa]
        | none => throwError "equiv sem prova do outro lado"
      if v.hasExprMVar || v.hasLevelMVar then throwError "mvar"
      return v) (fun _ => pure none)
    if let some v := r then return some (v, c)
  return none

end Busca

open Busca in
elab "#busca " ent:str sai:str : command => liftTermElabM do
  let rs ← raizes
  let linhas := (← IO.FS.lines ent.getString).toList.filter (· ≠ "")
  let cands ← candidatos rs
  IO.eprintln s!"candidatos: {cands.size}"
  let mut out : Array Json := #[]
  let mut k := 0
  for l in linhas do
    k := k + 1
    let ps := l.splitOn "\t"
    let row := ps[0]!; let cons := ps[1]!.toName
    let some ci := (← getEnv).find? cons
      | out := out.push (Json.mkObj [("linha", row), ("consumidor", toString cons), ("estado", "FORA")]); continue
    let hs ← forallTelescope ci.type fun xs _ => do
      let mut acc : Array Json := #[]
      for i in [0:xs.size] do
        let T ← inferType xs[i]!
        unless ← isProp T do continue
        let ctx := xs.extract 0 i
        let mut item : List (String × Json) := [("binder", toJson i), ("hipotese", toJson (← ppS T))]
        for (lado, alvo) in [("prova", T), ("refutacao", mkNot T)] do
          match ← (try Busca.fechar alvo cands 1 cons catch _ => pure none) with
          | some (v, c) =>
            let tipo ← mkForallFVars ctx alvo
            let valor ← mkLambdaFVars ctx v
            let nm := Name.mkStr (Name.mkStr `Ponte s!"r{row}") s!"{lado}{i}"
            let ok ← try
                addDecl (.thmDecl { name := nm, levelParams := [], type := ← instantiateMVars tipo, value := ← instantiateMVars valor })
                let ax ← collectAxioms nm
                pure (Json.mkObj [("termo", toString c), ("ponte", toString nm), ("axiomas", toJson (ax.map toString).toList), ("tipo", toJson (← ppS tipo))])
              catch e => pure (Json.mkObj [("termo", toString c), ("recusado", toJson ((← e.toMessageData.toString).take 300))])
            item := item ++ [(lado, ok)]
          | none => pure ()
        acc := acc.push (Json.mkObj item)
      return acc
    out := out.push (Json.mkObj [("linha", row), ("consumidor", toString cons), ("estado", "NO_AMBIENTE"), ("hipoteses", Json.arr hs)])
  IO.FS.writeFile sai.getString (Json.arr out).pretty
