import ATK.CookLevinTableau
open Lean
set_option pp.fullNames true

private def p04Constants : Expr → List Name
  | .const n _ => [n]
  | .app f a => p04Constants f ++ p04Constants a
  | .lam _ t b _ => p04Constants t ++ p04Constants b
  | .forallE _ t b _ => p04Constants t ++ p04Constants b
  | .letE _ t v b _ => p04Constants t ++ p04Constants v ++ p04Constants b
  | .mdata _ e => p04Constants e
  | .proj n _ e => n :: p04Constants e
  | _ => []

#check @ATK.CookLevinTableau.Lit
#print axioms ATK.CookLevinTableau.Lit
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.CookLevinTableau.Lit | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"


#check @ATK.CookLevinTableau.Cla
#print axioms ATK.CookLevinTableau.Cla
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.CookLevinTableau.Cla | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"


#check @ATK.CookLevinTableau.Sat
#print axioms ATK.CookLevinTableau.Sat
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.CookLevinTableau.Sat | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"


#check @ATK.CookLevinTableau.sat_append
#print axioms ATK.CookLevinTableau.sat_append
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.CookLevinTableau.sat_append | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"


#check @ATK.CookLevinTableau.sat_flatten
#print axioms ATK.CookLevinTableau.sat_flatten
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.CookLevinTableau.sat_flatten | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"

