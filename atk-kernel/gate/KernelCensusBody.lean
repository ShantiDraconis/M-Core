open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut own : Nat := 0
  let mut thms : Nat := 0
  let mut ax : Nat := 0
  for (n, ci) in env.constants.toList do
    total := total + 1
    let s := n.toString
    if s.startsWith "ATK." || s.startsWith "SD001" || (s.startsWith "_private.ATK.") then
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
      liftIO <| IO.println s!"CENSUS_DECL\t{kind}\t{s}"
  liftIO <| IO.println s!"CENSUS_TOTAL_ENV={total}"
  liftIO <| IO.println s!"CENSUS_PROJECT_NAMESPACE={own}"
  liftIO <| IO.println s!"CENSUS_PROJECT_THEOREMS={thms}"
  liftIO <| IO.println s!"CENSUS_PROJECT_AXIOMS={ax}"
