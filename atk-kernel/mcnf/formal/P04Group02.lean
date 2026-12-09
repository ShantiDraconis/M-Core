import ATK.SATemNP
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

#check @ATK.SATemNP.deBits
#print axioms ATK.SATemNP.deBits
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.SATemNP.deBits | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"


#check @ATK.SATemNP.Canonica
#print axioms ATK.SATemNP.Canonica
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.SATemNP.Canonica | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"


#check @ATK.SATemNP.deBits_bits
#print axioms ATK.SATemNP.deBits_bits
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.SATemNP.deBits_bits | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"


#check @ATK.SATemNP.canonica_bits
#print axioms ATK.SATemNP.canonica_bits
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.SATemNP.canonica_bits | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"


#check @ATK.SATemNP.deBits_ne_zero
#print axioms ATK.SATemNP.deBits_ne_zero
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.SATemNP.deBits_ne_zero | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"

