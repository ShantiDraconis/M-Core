import ATK.FinalRootSystemTerminal
namespace ATK.AxiomAudit
def Allowed (n : String) : Prop := n = "Classical.choice" ∨ n = "propext" ∨ n = "Quot.sound"
def Verified (names : List String) : Prop := ∀ n ∈ names, Allowed n
end ATK.AxiomAudit
