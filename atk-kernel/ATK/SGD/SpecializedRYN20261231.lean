import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! Arithmetic lemmas for the executable rational SGD specialist kernels.
No connection to a Clay terminal assertion is claimed. -/
open scoped BigOperators
namespace SGDRYNFinite

/-- A support bound implies nonnegativity of every finite polynomial
spectral test Q_k, including the exact weight of each atom. -/
theorem finite_qk_nonneg {ι : Type*} (s : Finset ι)
    (w e : ι → ℚ) (m L : ℚ) (k : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, m ≤ e i) :
    0 ≤ ∑ i ∈ s, w i * (e i - m) * (1 - e i / L)^(2*k) := by
  apply Finset.sum_nonneg
  intro i hi
  rw [mul_comm 2 k, pow_mul]
  exact mul_nonneg (mul_nonneg (hw i hi) (sub_nonneg.mpr (hg i hi)))
    (sq_nonneg _)

/-- A negative finite polynomial spectral test has at least one atom
below the proposed gap (with the original weights nonnegative). -/
theorem finite_qk_negative_has_below {ι : Type*} (s : Finset ι)
    (w e : ι → ℚ) (m L : ℚ) (k : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hn : (∑ i ∈ s, w i * (e i - m) * (1 - e i / L)^(2*k)) < 0) :
    ∃ i ∈ s, e i < m := by
  by_contra! h
  exact (not_lt_of_ge (finite_qk_nonneg s w e m L k hw h)) hn

/-- The witness atom actually carries strictly positive mass. -/
theorem finite_qk_negative_positive_mass {ι : Type*} (s : Finset ι)
    (w e : ι → ℚ) (m L : ℚ) (k : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hn : (∑ i ∈ s, w i * (e i - m) * (1 - e i / L)^(2*k)) < 0) :
    ∃ i ∈ s, 0 < w i ∧ e i < m := by
  by_contra! h
  apply (not_lt_of_ge (a:=0) (b:=∑ i ∈ s, w i * (e i - m) * (1 - e i / L)^(2*k))) ?_ hn
  apply Finset.sum_nonneg
  intro i hi
  rcases eq_or_lt_of_le (hw i hi) with hzero | hpos
  · rw [←hzero]
    simp
  · have hg := h i hi hpos
    rw [mul_comm 2 k,pow_mul]
    exact mul_nonneg (mul_nonneg (hw i hi) (sub_nonneg.mpr hg)) (sq_nonneg _)

/-- Exact two-mode radial variance identity; all cross terms retained. -/
theorem radial_variance_two (w₁ w₂ r₁ r₂ : ℚ) :
    (w₁+w₂)*(w₁*r₁^2+w₂*r₂^2)-(w₁*r₁+w₂*r₂)^2 =
      w₁*w₂*(r₁-r₂)^2 := by ring

/-- General finite weighted radial variance identity. The factor 1/2
accounts for ordered pairs, including the vanishing diagonal. -/
theorem radial_variance_finite {ι : Type*} (s : Finset ι)
    (w r : ι → ℚ) :
    (∑ i ∈ s, w i) * (∑ i ∈ s, w i * r i ^ 2) -
      (∑ i ∈ s, w i * r i)^2 =
    (1/2 : ℚ) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * (r i-r j)^2 := by
  have h : (∑ i ∈ s, ∑ j ∈ s, w i*w j*(r i-r j)^2) =
      (∑ i ∈ s, ∑ j ∈ s, ((w i*r i^2)*w j + w i*(w j*r j^2) -
        2*(w i*r i)*(w j*r j))) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  ring

/-- Nonnegative finite radial variance follows directly from the pair sum. -/
theorem radial_variance_finite_nonneg {ι : Type*} (s : Finset ι)
    (w r : ι → ℚ) (hw : ∀ i ∈ s, 0≤w i) :
    0 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * r i ^ 2) -
      (∑ i ∈ s, w i * r i)^2 := by
  rw [radial_variance_finite]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)

/-- Scalar energy/interpolation identities in the countermodel are exact.
This is not a PDE solution, nor a counterexample to global regularity. -/
theorem scalar_countermodel (h : ℚ) (hh : 0<h) :
    (-2/h)+2*(1/h)=0 ∧
    (4*h)*(1/(4*h^3))=(1/h)^2 ∧
    (1/(2*h^3))-2*(1/(4*h^3))=0 := by
  have hn : h≠0 := hh.ne'
  constructor
  · ring
  · constructor <;> field_simp [hn] <;> ring

/-- One Schur elimination step completes the square without dropping
the coupling term. This is the exact scalar kernel of the rational
finite Gram engine, not the infinite Báez-Duarte limit. -/
theorem schur_scalar_exact (s u d D : ℚ) (hs : s≠0) :
    D - 2*u*d + s*d^2 = D-u^2/s + s*(d-u/s)^2 := by
  field_simp [hs]
  ring

#print axioms finite_qk_nonneg
#print axioms finite_qk_negative_has_below
#print axioms finite_qk_negative_positive_mass
#print axioms radial_variance_two
#print axioms radial_variance_finite
#print axioms radial_variance_finite_nonneg
#print axioms scalar_countermodel
#print axioms schur_scalar_exact
end SGDRYNFinite
