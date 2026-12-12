import ATK.FinalRootSystemTerminal
namespace ATK.CycleElimination
theorem noSelf {α : Type} (e : α → α → Prop) (r : α → Nat) (h : ∀ a b, e a b → r a < r b) (a : α) : ¬ e a a := fun ha => Nat.lt_irrefl _ (h a a ha)
end ATK.CycleElimination
