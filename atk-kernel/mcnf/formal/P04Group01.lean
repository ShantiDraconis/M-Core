import ATK.TranscodificadoresFC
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

#check @ATK.TranscodificadoresFC.encFC_nil
#print axioms ATK.TranscodificadoresFC.encFC_nil
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.TranscodificadoresFC.encFC_nil | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"

#check @ATK.TranscodificadoresFC.encFC_cons
#print axioms ATK.TranscodificadoresFC.encFC_cons
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.TranscodificadoresFC.encFC_cons | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"

#check @ATK.TranscodificadoresFC.length_encFC
#print axioms ATK.TranscodificadoresFC.length_encFC
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.TranscodificadoresFC.length_encFC | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"

#check @ATK.TranscodificadoresFC.encFCPar_eq
#print axioms ATK.TranscodificadoresFC.encFCPar_eq
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.TranscodificadoresFC.encFCPar_eq | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"

#check @ATK.TranscodificadoresFC.delimit_encFC_nil
#print axioms ATK.TranscodificadoresFC.delimit_encFC_nil
run_cmd do
  let env ← getEnv
  let some ci := env.find? `ATK.TranscodificadoresFC.delimit_encFC_nil | throwError "P04 declaration missing"
  logInfo m!"P04_TYPE_DEPS {ci.name}: {(String.intercalate "," ((p04Constants ci.type).eraseDups.map Name.toString))}"
  match ci.value? (allowOpaque := true) with
  | some v => logInfo m!"P04_BODY_DEPS {ci.name}: {(String.intercalate "," ((p04Constants v).eraseDups.map Name.toString))}"
  | none => throwError "P04 body unavailable"
