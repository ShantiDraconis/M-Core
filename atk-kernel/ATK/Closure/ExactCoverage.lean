import Mathlib
namespace ATK.Closure.ExactCoverage
def residual {I : Type*} [Fintype I] (v : I → Bool) : ℕ :=
  ∑ i, if v i then 0 else 1

theorem zero_iff {I : Type*} [Fintype I] (v : I → Bool) :
    residual v = 0 ↔ ∀ i, v i = true := by
  unfold residual
  constructor
  · intro h i
    have hi := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    cases hv : v i
    · simp [hv] at hi
    · rfl
  · intro h
    simp [h]

theorem sound_closure {I : Type*} [Fintype I] (v : I → Bool)
    (P : I → Prop) (sound : ∀ i, v i = true → P i)
    (h : residual v = 0) : ∀ i, P i :=
  fun i => sound i ((zero_iff v).mp h i)

end ATK.Closure.ExactCoverage
#print axioms ATK.Closure.ExactCoverage.zero_iff
#print axioms ATK.Closure.ExactCoverage.sound_closure
