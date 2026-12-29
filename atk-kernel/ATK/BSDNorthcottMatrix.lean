import ATK.BSDRegulatorLowRank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Order.Floor.Ring

open scoped BigOperators
open Matrix Finset

namespace ATK.BSDNorthcottMatrix

def quad {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) : ℝ :=
  x ⬝ᵥ (M *ᵥ x)

theorem quad_bound {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ)
    (h : ∀ i, |x i| ≤ 1) :
    |quad M x| ≤ ∑ i, ∑ j, |M i j| := by
  unfold quad
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (h j) (abs_nonneg (M i j))
  have h2 := mul_le_mul_of_nonneg_left (by simpa using h1) (abs_nonneg (x i))
  have h3 := mul_le_mul_of_nonneg_right (h i) (abs_nonneg (M i j))
  exact h2.trans (by simpa using h3)

theorem det_ne_zero_of_finite_lattice_sublevel {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℝ) (hs : M.IsSymm)
    (hf : ∀ C : ℝ, {z : Fin r → ℤ | quad M (fun i => (z i : ℝ)) ≤ C}.Finite) :
    M.det ≠ 0 := by
  classical
  intro hd
  obtain ⟨v,hv,hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := hi
  let w := (v i)⁻¹ • v
  have hwi : w i = 1 := by
    simp [w, Pi.smul_apply, smul_eq_mul, hi]
  have hMw : M *ᵥ w = 0 := by simp [w, Matrix.mulVec_smul, hMv]
  let z : ℕ → Fin r → ℤ := fun n j => ⌊(n : ℝ) * w j⌋
  let e : ℕ → Fin r → ℝ := fun n j => (z n j : ℝ) - (n : ℝ) * w j
  have he (n : ℕ) (j : Fin r) : |e n j| ≤ 1 := by
    have h1 := Int.floor_le ((n : ℝ) * w j)
    have h2 := Int.lt_floor_add_one ((n : ℝ) * w j)
    change |((⌊(n : ℝ) * w j⌋ : ℤ) : ℝ) - (n : ℝ) * w j| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hz (n : ℕ) : (fun j => (z n j : ℝ)) = e n + (n : ℝ) • w := by
    funext j
    simp [e, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hzq (n : ℕ) : quad M (fun j => (z n j : ℝ)) = quad M (e n) := by
    rw [hz, quad, Matrix.mulVec_add, Matrix.mulVec_smul, hMw, smul_zero, add_zero,
      add_dotProduct, hs.dotProduct_mulVec_comm (x := (n : ℝ) • w),
      Matrix.mulVec_smul, hMw, smul_zero, dotProduct_zero, add_zero]
    rfl
  let C := ∑ i, ∑ j, |M i j|
  have hb (n : ℕ) : z n ∈ {z : Fin r → ℤ | quad M (fun i => (z i : ℝ)) ≤ C} := by
    change quad M (fun j => (z n j : ℝ)) ≤ C
    rw [hzq]
    exact (le_abs_self _).trans (quad_bound M (e n) (he n))
  have hfin := (hf C).to_subtype
  obtain ⟨m,n,hmn,hm⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨z n,hb n⟩ : {z : Fin r → ℤ | quad M (fun i => (z i : ℝ)) ≤ C}))
  have hmn' : z m i = z n i := congrFun (congrArg Subtype.val hm) i
  simp [z, hwi] at hmn'
  exact hmn hmn'

end ATK.BSDNorthcottMatrix

#print axioms ATK.BSDNorthcottMatrix.quad_bound
#print axioms ATK.BSDNorthcottMatrix.det_ne_zero_of_finite_lattice_sublevel
