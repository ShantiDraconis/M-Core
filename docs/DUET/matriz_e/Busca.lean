import ATKExtra
open Lean Meta

def alvos : List Name := [
  `ATK.Termos.RH.produtor, `ATK.Termos.Beal.produtor, `ATK.Termos.NS.produtorO3, `ATK.Termos.PNP.produtorO4,
  `ATK.Termos.BSD.ponteB6, `ATK.Termos.BSD.produtorO6, `ATK.Termos.BSD.produtorO7, `ATK.Termos.Hodge.ponteB5,
  `ATK.Termos.Hodge.produtorO5, `ATK.Termos.YM.ponteB7, `ATK.Termos.YM.produtorO8,
  `RiemannHypothesis, `ATK.BealFermatDescent.ExclusaoResidualDescida,
  `ATK.Conditional.Beal.BealConjecture]

run_meta do
  let env ← getEnv
  let alvosOk := alvos.filter env.contains
  IO.println s!"alvos: {alvosOk}"
  let mut porAlvo : Std.HashMap Name (Nat × Nat) := {}
  let cands := env.constants.map₁.fold (fun acc n ci => if n.getRoot == `ATK && !n.isInternal then acc.push (n, ci) else acc) #[]
  IO.println s!"ATK consts: {cands.size}"
  for (n, ci) in cands do
    unless ci matches .thmInfo _ do continue
    if n.isInternal then continue
    unless n.getRoot == `ATK do continue
    let r ← try
        forallTelescope ci.type fun xs body => do
          let some h := body.getAppFn.constName? | return none
          unless alvosOk.contains h do return none
          let mut hs : Array String := #[]
          for x in xs do
            let t ← inferType x
            if (← isProp t) && (← isClass? t).isNone then
              hs := hs.push (toString ((t.getAppFn.constName?).getD `_))
          return some (h, hs)
      catch _ => pure none
    if let some (h, hs) := r then
      let (a, b) := porAlvo.getD h (0, 0)
      porAlvo := porAlvo.insert h (a + 1, if hs.isEmpty then b + 1 else b)
      IO.println s!"{h}\t{n}\t{hs.size}\t{hs.toList}"
  for (h, (a, b)) in porAlvo.toList do
    IO.println s!"RESUMO\t{h}\tteoremas={a}\tsem_hipotese_Prop={b}"
