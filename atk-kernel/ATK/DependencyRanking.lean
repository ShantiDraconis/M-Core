import ATK.FinalRootSystemTerminal
namespace ATK.DependencyRanking
theorem closure {α : Type} (e : α → α → Prop) (r : α → Nat) (h : ∀ a b, e a b → r a < r b) : WellFounded e := ATK.DependencyClosure.ranked e r h
end ATK.DependencyRanking
