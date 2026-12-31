import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Basic

namespace ATK.BSDOrbitTranslation

/-- Every orbit translated by a fixed element has exactly the same cardinal.
When `F g = g • P`, this is the coboundary-vs-orbit cardinal identity; no
finiteness of the group or orbit is required. -/
theorem range_card_sub_const {G A : Type*} [AddGroup A] (F : G → A) (P : A) :
    Nat.card (Set.range (fun g => F g - P)) = Nat.card (Set.range F) := by
  let e : Set.range (fun g => F g-P) ≃ Set.range F :=
    { toFun := fun x => ⟨x.val + P, by
        obtain ⟨g,hg⟩ := x.property
        refine ⟨g,?_⟩
        rw [← hg,sub_add_cancel]⟩
      invFun := fun x => ⟨x.val - P, by
        obtain ⟨g,hg⟩ := x.property
        refine ⟨g,?_⟩
        change F g - P = x.val - P
        rw [hg]⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val P)
      right_inv := fun x => Subtype.ext (sub_add_cancel x.val P) }
  exact Nat.card_congr e

set_option pp.fullNames true
#print axioms range_card_sub_const
end ATK.BSDOrbitTranslation
