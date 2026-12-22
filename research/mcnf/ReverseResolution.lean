import Mathlib

namespace MCNF

/-- A many-to-one classification cannot have a global left inverse. -/
theorem lost_information {X S : Type*} (q : X → S)
    (x y : X) (hne : x ≠ y) (heq : q x = q y) :
    ¬ ∃ r : S → X, Function.LeftInverse r q := by
  rintro ⟨r, hr⟩
  apply hne
  calc
    x = r (q x) := (hr x).symm
    _ = r (q y) := congrArg r heq
    _ = y := hr y

/-- Cross-family overlap is exactly the existence of a shared source. -/
theorem shared_source {X A B : Type*}
    (q : X → A) (r : X → B) (a : A) (b : B) :
    (({x | q x = a} : Set X) ∩ {x | r x = b}).Nonempty ↔
    ∃ x, q x = a ∧ r x = b := by
  rfl

/-- The scalar fixed-point equation after a full cyclic recurrence
    has a unique solution when its multiplier is not one. -/
theorem cyclic_scalar_unique (w s p q : ℚ)
    (hw : w ≠ 1) (hp : p = s + w * p) (hq : q = s + w * q) :
    p = q := by
  have h : (1 - w) * (p - q) = 0 := by nlinarith [hp, hq]
  rcases mul_eq_zero.mp h with h | h
  · exfalso
    apply hw
    linarith
  · linarith

end MCNF
