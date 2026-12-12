import ATK.FinalRootSystemTerminal
namespace ATK.ModelFaithfulness
def Faithful {α β : Type} (f : α → β) (P : α → Prop) (Q : β → Prop) : Prop := ∀ a, P a ↔ Q (f a)
end ATK.ModelFaithfulness
