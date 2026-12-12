import ATK.FinalRootSystemTerminal
import ATK.ConcreteVerification
namespace ATK.FinalRootSystemComplete
def Root := { i : ATK.ConcreteIndex.Index // ATK.ConcreteVerification.Verified i }
theorem sound (r : Root) : ATK.SemanticAudit.Verified r.val.scope := r.property
end ATK.FinalRootSystemComplete
