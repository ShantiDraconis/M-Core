import Lean
import ATK.FinalRootSystemWitness

open Lean Elab Command

namespace ATK.SemanticDependencyGraph

/-- Constants occurring in elaborated expressions, not lexical tokens. -/
partial def constants : Expr → List Name
  | .const n _ => [n]
  | .app f a => constants f ++ constants a
  | .lam _ t b _ => constants t ++ constants b
  | .forallE _ t b _ => constants t ++ constants b
  | .letE _ t v b _ => constants t ++ constants v ++ constants b
  | .mdata _ e => constants e
  | .proj n _ e => n :: constants e
  | _ => []

/-- Direct references in the declaration type and available kernel value. -/
def direct (ci : ConstantInfo) : List Name :=
  (constants ci.type ++ (ci.value?.map constants).getD []).eraseDups

elab "#semantic_deps " n:ident : command => do
  let env ← getEnv
  let name := n.getId
  match env.find? name with
  | none => throwError "Missing declaration {name}"
  | some ci =>
    for dep in direct ci do
      unless (env.find? dep).isSome do
        throwError "Unresolved dependency {dep}"
      logInfo m!"SEMANTIC_EDGE {name} {dep}"

end ATK.SemanticDependencyGraph

#semantic_deps ATK.FinalRootSystemWitness.recovered_witness
#semantic_deps ATK.FinalRootSystem.composition_sound
#semantic_deps ATK.BSDUniversalCoefficientBound.global_bound
#semantic_deps ATK.NSCriterio.criterio
#semantic_deps ATK.MordellWeilGeral.mordellWeil
