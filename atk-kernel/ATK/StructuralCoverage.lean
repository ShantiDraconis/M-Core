import ATK.FinalRootSystemTerminal
namespace ATK.StructuralCoverage
def Covered (s : ATK.SemanticAudit.Scope) : Prop := ∀ n, s.required n → s.covered n
end ATK.StructuralCoverage
