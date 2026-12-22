import ATK
import ATKExtra
open Lean Meta

/-! Varredura: Props fechadas (definições sem argumentos explícitos, tipo `Prop`) do kernel usadas
como hipótese em teoremas, com contagem de teoremas que dependem de cada uma, e axiomas
declarados fora do núcleo do Lean. Saída: JSON por linha. -/

def isOurs (n : Name) : Bool :=
  let r := n.getRoot
  r == `ATK || r == `MCore || r == `IMath || r == `SD001Geometry || r == `SD001Zero

partial def hypHeads (e : Expr) (acc : Array Name) : MetaM (Array Name) := do
  match e with
  | .forallE _ d b bi =>
    let acc := match d.getAppFn with
      | .const c _ => if bi.isExplicit then acc.push c else acc
      | _ => acc
    hypHeads b acc
  | _ => return acc

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ATK}, {module := `ATKExtra}] {} (trustLevel := 1024)
  let ctx : Core.Context := { fileName := "<sweep>", fileMap := default }
  let st : Core.State := { env }
  let act : MetaM Unit := do
    let mut counts : Std.HashMap Name Nat := {}
    let mut axs : Array Name := #[]
    for (n, ci) in env.constants.toList do
      if !isOurs n then continue
      match ci with
      | .axiomInfo _ => axs := axs.push n
      | .thmInfo t =>
        let hs ← hypHeads t.type #[]
        for c in hs do
          if isOurs c then
            match env.find? c with
            | some (.defnInfo d) =>
              if d.type.isProp then counts := counts.insert c (counts.getD c 0 + 1)
            | _ => pure ()
      | _ => pure ()
    for a in axs do IO.println s!"AXIOM {a}"
    let arr := counts.toArray.qsort (fun a b => a.2 > b.2)
    for (c, k) in arr do
      let m := (env.getModuleIdxFor? c).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `none
      IO.println s!"HYP {k} {c} {m}"
  discard <| (act.run' {}).toIO ctx st
