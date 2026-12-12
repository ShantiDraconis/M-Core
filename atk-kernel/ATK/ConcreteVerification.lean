import ATK.FinalRootSystemTerminal
import ATK.ConcreteIndex
namespace ATK.ConcreteVerification
def Verified (i : ATK.ConcreteIndex.Index) : Prop := ATK.SemanticAudit.Verified i.scope
end ATK.ConcreteVerification
