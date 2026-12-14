open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut own : Nat := 0
  let mut thms : Nat := 0
  let mut ax : Nat := 0
  let mut unknown : Nat := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    total := total + 1
    let s := n.toString
    let origin := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
    let mod := origin.getD `UnknownOrigin
    if origin.isNone then unknown := unknown + 1
    modules := modules.insert mod (modules.getD mod 0 + 1)
    if mod.toString.startsWith "ATK." || mod.toString == "ATK" then
      own := own + 1
      let kind := match ci with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "definition"
        | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quotient"
      if kind == "theorem" then thms := thms + 1
      if kind == "axiom" then ax := ax + 1
      liftIO <| IO.println s!"CENSUS_DECL\t{mod}\t{kind}\t{s}"
  for (mod, count) in modules.toList do
    liftIO <| IO.println s!"CENSUS_MODULE\t{mod}\t{count}"
  liftIO <| IO.println s!"CENSUS_UNKNOWN_ORIGIN={unknown}"
  liftIO <| IO.println s!"CENSUS_TOTAL_ENV={total}"
  liftIO <| IO.println s!"CENSUS_PROJECT_MODULES={own}"
  liftIO <| IO.println s!"CENSUS_PROJECT_THEOREMS={thms}"
  liftIO <| IO.println s!"CENSUS_PROJECT_AXIOMS={ax}"
