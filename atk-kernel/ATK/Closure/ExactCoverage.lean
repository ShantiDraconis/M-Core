import Mathlib
namespace ATK.Closure.ExactCoverage
def residual {I : Type*} [Fintype I] (v : I → Bool) : ℕ :=
  ∑ i, if v i then 0 else 1

theorem zero_iff {I : Type*} [Fintype I] (v : I → Bool) :
    residual v = 0 ↔ ∀ i, v i = true := by
  classical
  constructor
  · intro h i
    have hi : (if v i then 0 else 1 : ℕ) ≤ residual v := by
      unfold residual
      exact Finset.single_le_sum (f := fun j => if v j then 0 else 1) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [h] at hi
    cases hv : v i <;> simp_all
  · intro h
    simp [residual, h]

theorem sound_closure {I : Type*} [Fintype I] (v : I → Bool)
    (P : I → Prop) (sound : ∀ i, v i = true → P i)
    (h : residual v = 0) : ∀ i, P i :=
  fun i => sound i ((zero_iff v).mp h i)

end ATK.Closure.ExactCoverage
#print axioms ATK.Closure.ExactCoverage.zero_iff
#print axioms ATK.Closure.ExactCoverage.sound_closure
