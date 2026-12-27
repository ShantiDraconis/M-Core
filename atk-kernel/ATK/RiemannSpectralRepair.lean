import ATK.BaseRiemannXi
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
Corrects the historical all-vector spectral premise, which included the zero
vector. No axiomatized Riemann operator and no placeholder conclusion are used.
The exact zeta-to-operator embedding is still a mathematical obligation.
-/
namespace ATK.RiemannSpectralRepair
open Complex LinearMap Module.End ATK.BaseRiemannXi
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Exact eigenvectors must be nonzero. -/
theorem symmetric_eigenvector_im_zero (H : E →ₗ[ℂ] E)
    (hH : H.IsSymmetric) (z : ℂ) (v : E) (hv : v ≠ 0)
    (he : H v = z • v) : z.im = 0 := by
  have heig : Module.End.HasEigenvector H z v :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩
  exact Complex.conj_eq_iff_im.mp (hH.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector heig))

/-- A quantitative producer: the imaginary component is bounded by the norm of
the residual on every unit vector. Exact eigenvectors are not needed. -/
theorem unit_residual_bound (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric)
    (z : ℂ) (v : E) (hv : ‖v‖ = 1) :
    |z.im| ≤ ‖H v - z • v‖ := by
  have hi : (inner ℂ v (H v - z • v)).im = -z.im := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    simp
    exact hH.im_inner_self_apply v
  calc
    |z.im| = |(inner ℂ v (H v - z • v)).im| := by rw [hi, abs_neg]
    _ ≤ ‖inner ℂ v (H v - z • v)‖ := Complex.abs_im_le_norm _
    _ ≤ ‖v‖ * ‖H v - z • v‖ := norm_inner_le_norm _ _
    _ = ‖H v - z • v‖ := by rw [hv, one_mul]

/-- Approximate eigenvectors with arbitrarily small residual are enough. -/
theorem approximate_eigenvalue_im_zero (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric)
    (z : ℂ) (h : ∀ ε : ℝ, 0 < ε → ∃ v : E, ‖v‖ = 1 ∧ ‖H v - z • v‖ < ε) :
    z.im = 0 := by
  by_contra hz
  have hp : 0 < |z.im| := abs_pos.mpr hz
  obtain ⟨v,hv,hres⟩ := h |z.im| hp
  exact (not_lt_of_ge (unit_residual_bound H hH z v hv)) hres

/-- Corrected consumer using genuine completed zeta and the official Mathlib
RiemannHypothesis, not the historical True placeholder. -/
theorem rh_of_approximate_zero_embedding (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric)
    (hEmbed : ∀ z : ℂ, riemannXi (1/2 + z * I) = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ v : E, ‖v‖ = 1 ∧ ‖H v - z • v‖ < ε) :
    RiemannHypothesis := by
  apply riemannHypothesis_iff_Xi.mpr
  intro z hz
  exact approximate_eigenvalue_im_zero H hH z (hEmbed z hz)

/-- The stronger, exact nonzero-eigenvector embedding is also admissible. -/
theorem rh_of_exact_zero_embedding (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric)
    (hEmbed : ∀ z : ℂ, riemannXi (1/2 + z * I) = 0 →
      ∃ v : E, v ≠ 0 ∧ H v = z • v) :
    RiemannHypothesis := by
  apply riemannHypothesis_iff_Xi.mpr
  intro z hz
  obtain ⟨v,hv,he⟩ := hEmbed z hz
  exact symmetric_eigenvector_im_zero H hH z v hv he

/-- Relative residual inequality without a chosen normalization. This is
valid on every vector, with no condition on the size of the operator. -/
theorem relative_residual_bound (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric)
    (z : ℂ) (v : E) :
    |z.im| * ‖v‖ ≤ ‖H v - z • v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hi : (inner ℂ v (H v - z • v)).im = -z.im * ‖v‖ ^ 2 := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hzero : (inner ℂ v (H v)).im = 0 := hH.im_inner_self_apply v
      simp [pow_two, Complex.mul_im, Complex.mul_re,hzero] <;> ring
    have hc := (Complex.abs_im_le_norm (inner ℂ v (H v - z • v))).trans
      (norm_inner_le_norm v (H v - z • v))
    rw [hi, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖v‖)] at hc
    apply (mul_le_mul_iff_of_pos_right hnv).mp
    calc
      |z.im| * ‖v‖ * ‖v‖ = |z.im| * ‖v‖ ^ 2 := by ring
      _ ≤ ‖v‖ * ‖H v - z • v‖ := hc
      _ = ‖H v - z • v‖ * ‖v‖ := mul_comm _ _

/-- A residual certificate may be homogeneous in the nonzero input vector.
No unit-vector reconstruction or finite-dimensional spectral decomposition is
required. -/
theorem rh_of_relative_zero_embedding (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric)
    (hEmbed : ∀ z : ℂ, riemannXi (1/2 + z * I) = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ v : E, v ≠ 0 ∧ ‖H v - z • v‖ < ε * ‖v‖) :
    RiemannHypothesis := by
  apply riemannHypothesis_iff_Xi.mpr
  intro z hz
  by_contra hzi
  obtain ⟨v,hv,hres⟩ := hEmbed z hz |z.im| (abs_pos.mpr hzi)
  exact (not_lt_of_ge (relative_residual_bound H hH z v)) hres

#print axioms relative_residual_bound
#print axioms rh_of_relative_zero_embedding
#print axioms symmetric_eigenvector_im_zero
#print axioms unit_residual_bound
#print axioms approximate_eigenvalue_im_zero
#print axioms rh_of_approximate_zero_embedding
#print axioms rh_of_exact_zero_embedding
end ATK.RiemannSpectralRepair
