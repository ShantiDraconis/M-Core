import ATK.CertificateIntegration
namespace ATK.FinalRootSystemTerminal
open ATK.SemanticAudit
/-- The scope must be fixed externally; this type does not assert its inhabitance. -/
def Root (s : Scope) := { r : ATK.FinalRootSystemWitness.RecoveredWitness // Verified s }
theorem verified_of_root {s : Scope} (r : Root s) : Verified s := r.property
end ATK.FinalRootSystemTerminal
