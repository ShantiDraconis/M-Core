import Mathlib
namespace ATK.GeneratingLaws
universe u v
structure GeneratingLaw where
  Domain : Type u
  Witness : Domain → Type v
  Valid : (x : Domain) → Witness x → Prop
def Realized (L : GeneratingLaw) := (x : L.Domain) → {w : L.Witness x // L.Valid x w}
theorem law_of_generator (L : GeneratingLaw) (G : Realized L) : ∀ x : L.Domain, ∃ w : L.Witness x, L.Valid x w := fun x => ⟨(G x).val, (G x).property⟩
end ATK.GeneratingLaws
