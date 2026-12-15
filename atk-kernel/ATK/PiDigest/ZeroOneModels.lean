import Mathlib

/-!
# Where "0 = 1" holds, and what it does to a closure (new in M-Core)

* In the circle `ℝ/ℤ`, where every tail `Cₙ = fract(10ⁿx)` lives, the points 0 and 1 coincide.
* In a ring, `0 = 1` forces every element to be 0.
* Taken as a hypothesis in ℕ, `0 = 1` proves every statement together with its negation,
  in particular `RiemannHypothesis ∧ ¬ RiemannHypothesis`. A closure obtained from it carries no
  information, and `gate/check_gate.py` rejects any extra axiom.

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. Lemma names checked
against Mathlib `56a00585` and Lean `v4.35.0` sources; not yet compiled.
-/

namespace ATK.PiDigest.ZeroOneModels

theorem one_eq_zero_on_circle : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period (1 : ℝ)

theorem fract_one_eq_fract_zero : Int.fract (1 : ℝ) = Int.fract 0 := by simp

theorem collapse {R : Type*} [Semiring R] (h : (0 : R) = 1) (x : R) : x = 0 := by
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x

theorem explosion (h : (0 : ℕ) = 1) (P : Prop) : P ∧ ¬ P := absurd h (by decide)

theorem explosion_RH (h : (0 : ℕ) = 1) : RiemannHypothesis ∧ ¬ RiemannHypothesis := explosion h _

#print axioms one_eq_zero_on_circle
#print axioms fract_one_eq_fract_zero
#print axioms collapse
#print axioms explosion
#print axioms explosion_RH

end ATK.PiDigest.ZeroOneModels
