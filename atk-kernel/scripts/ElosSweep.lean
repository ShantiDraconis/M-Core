import ATK
import ATKExtra
open Lean Meta

/-! Inventário de elos das sete obrigações: todo teorema do kernel cuja conclusão é `Pᵢ`, `¬Pᵢ`
ou `Pᵢ ↔ G`, ou que tem `Pᵢ` como hipótese explícita. Saída: uma linha JSON por teorema. -/

def isOurs (n : Name) : Bool :=
  let r := n.getRoot
  r == `ATK || r == `MCore || r == `IMath || r == `SD001Geometry || r == `SD001Zero

def alvos : List (Name × String) :=
  [(`RiemannHypothesis, "RH"), (`ATK.EnunciadosOficiais.RH, "RH"),
   (`ATK.Conditional.Beal.BealConjectureQ, "Beal"), (`ATK.EnunciadosOficiais.Beal, "Beal"),
   (`ATK.ClosedMathReal.NSReal, "NS"), (`ATK.EnunciadosOficiais.NS, "NS"),
   (`ATK.LigacaoPNP.PneNPQ, "PNP"), (`ATK.EnunciadosOficiais.PNP, "PNP"),
   (`ATK.YMOS.YM_OS, "YM"), (`ATK.YMOficial.YMClay, "YM"), (`ATK.EnunciadosOficiais.YM, "YM"),
   (`ATK.BSDRefinada.ClayBSDCompleto, "BSD"), (`ATK.LigacaoBSD.ClayBSD, "BSD"),
   (`ATK.EnunciadosOficiais.BSD, "BSD"),
   (`ATK.HodgeOficial.HodgeOficial, "Hodge"), (`ATK.EnunciadosOficiais.Hodge, "Hodge")]

def alvoDe (e : Expr) : Option String :=
  match e.getAppFn.constName? with
  | some c => (alvos.find? (·.1 == c)).map (·.2)
  | none => none

def negAlvo (e : Expr) : Option String :=
  if e.isAppOfArity ``Not 1 then alvoDe e.appArg! else
  match e with
  | .forallE _ d b _ => if b.isConstOf ``False then alvoDe d else none
  | _ => none

def headStr (e : Expr) : String :=
  match e.getAppFn.constName? with
  | some c => toString c
  | none => "?"

def esc (s : String) : String := s.replace "\\" "\\\\" |>.replace "\"" "\\\""

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ATK}, {module := `ATKExtra}] {} (trustLevel := 1024)
  let ctx : Core.Context := { fileName := "<elos>", fileMap := default, maxHeartbeats := 0 }
  let st : Core.State := { env }
  let act : MetaM Unit := do
    for (n, ci) in env.constants.toList do
      if !isOurs n then continue
      let .thmInfo t := ci | continue
      if n.isInternalDetail then continue
      let m := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `none
      try
        forallTelescopeReducing t.type fun xs concl => do
          let mut hyps : Array String := #[]
          let mut hypAlvos : Array String := #[]
          for x in xs do
            let ty ← inferType x
            if (← isProp ty) then
              match alvoDe ty with
              | some a => hypAlvos := hypAlvos.push a
              | none => hyps := hyps.push (headStr ty)
          let out (kind alvo outro : String) : MetaM Unit := do
            let hs := ",".intercalate (hyps.toList.map fun h => s!"\"{esc h}\"")
            IO.println s!"\{\"tipo\":\"{kind}\",\"alvo\":\"{alvo}\",\"teorema\":\"{n}\",\"modulo\":\"{m}\",\"outro\":\"{esc outro}\",\"hipoteses\":[{hs}]}"
          if concl.isAppOfArity ``Iff 2 then
            let a := concl.appFn!.appArg!
            let b := concl.appArg!
            match alvoDe a, alvoDe b with
            | some x, _ => out "EQUIV" x (headStr b)
            | none, some y => out "EQUIV" y (headStr a)
            | none, none =>
              match negAlvo a, negAlvo b with
              | some x, _ => out "EQUIV_NEG" x (headStr b)
              | none, some y => out "EQUIV_NEG" y (headStr a)
              | none, none =>
                for h in hypAlvos do out "NECESSARIO" h (headStr concl)
          else match alvoDe concl with
            | some x => out "SUFICIENTE" x ("+".intercalate hypAlvos.toList)
            | none =>
              match negAlvo concl with
              | some x => out "REFUTA" x ""
              | none => for h in hypAlvos do out "NECESSARIO" h (headStr concl)
      catch _ => pure ()
  discard <| (act.run' {}).toIO ctx st
