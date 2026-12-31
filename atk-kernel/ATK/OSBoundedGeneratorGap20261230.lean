import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Algebra.Algebra.Spectrum.Pi
import ATK.OSPolynomialClustering20261230
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
set_option autoImplicit false
open scoped Pointwise
namespace ATK.OSBoundedGeneratorGap

theorem spectral_gap_of_heat_norm {A : Type*} [CStarAlgebra A] [NormOneClass A]
    (H : A) (hH : IsSelfAdjoint H) (m : ℝ)
    (hheat : ‖NormedSpace.exp (-H)‖ ≤ Real.exp (-m)) :
    ∀ z ∈ spectrum ℂ H, z.im = 0 ∧ m ≤ z.re := by
  intro z hz
  have hneg : -z ∈ spectrum ℂ (-H) := by
    rw [←spectrum.neg_eq]
    simpa only [Set.mem_neg,neg_neg] using hz
  have he := spectrum.exp_mem_exp (-H) hneg
  have hn := spectrum.norm_le_norm_of_mem he
  rw [←Complex.exp_eq_exp_ℂ,Complex.norm_exp,Complex.neg_re] at hn
  have hreal := Real.exp_le_exp.mp (hn.trans hheat)
  exact ⟨hH.im_eq_zero_of_mem_spectrum hz, by linarith⟩

theorem block_spectral_gap_of_heat_norm {A B : Type*} [CStarAlgebra A] [NormOneClass A]
    [Ring B] [Algebra ℂ B] (φ : ℂ × A →ₐ[ℂ] B)
    (H : A) (hH : IsSelfAdjoint H) (m : ℝ)
    (hheat : ‖NormedSpace.exp (-H)‖ ≤ Real.exp (-m)) :
    ∀ z ∈ spectrum ℂ (φ (0,H)), z = 0 ∨ (z.im = 0 ∧ m ≤ z.re) := by
  intro z hz
  have hpre := AlgHom.spectrum_apply_subset φ ((0:ℂ),H) hz
  rw [Prod.spectrum_eq,spectrum.zero_eq] at hpre
  rcases hpre with hzero | hexc
  · exact Or.inl (Set.mem_singleton_iff.mp hzero)
  · exact Or.inr (spectral_gap_of_heat_norm H hH m hheat z hexc)

#print axioms spectral_gap_of_heat_norm
#print axioms block_spectral_gap_of_heat_norm
end ATK.OSBoundedGeneratorGap

set_option autoImplicit false
open scoped InnerProductSpace
namespace ATK.OSBoundedGeneratorGap

theorem block_gap_from_OS_polynomial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) {E B : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    [Ring B] [Algebra ℂ B]
    (φ : ℂ × (E →L[ℂ] E) →ₐ[ℂ] B)
    (J : E →ₗᵢ[ℂ] D.Hil)
    (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (m : ℝ)
    (hclu : ∀ f : V, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ t, 0 ≤ t →
      ‖D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f‖ ≤
        C * (1+t)^N * Real.exp (-(m*t)))
    (horth : ∀ w, ⟪D.ι D.Ω,J w⟫_ℂ = 0)
    (hJ : ∀ w, J ((NormedSpace.exp (-H)) w) = D.P 1 (J w)) :
    ∀ z ∈ spectrum ℂ (φ (0,H)), z = 0 ∨ (z.im = 0 ∧ m ≤ z.re) := by
  have hnorm : ‖NormedSpace.exp (-H)‖ ≤ Real.exp (-m) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro w
    have hP : ‖D.P 1 (J w)‖ ≤ Real.exp (-m) * ‖J w‖ := by
      simpa only [mul_one] using ATK.OSPolynomialClustering.lacuna_OS_polynomial
        D hclu (J w) (horth w) 1 (by norm_num)
    calc
      ‖(NormedSpace.exp (-H)) w‖ = ‖J ((NormedSpace.exp (-H)) w)‖ := (J.norm_map _).symm
      _ = ‖D.P 1 (J w)‖ := by rw [hJ]
      _ ≤ Real.exp (-m) * ‖J w‖ := hP
      _ = _ := by rw [J.norm_map]
  exact block_spectral_gap_of_heat_norm φ H hH m hnorm

#print axioms block_gap_from_OS_polynomial
end ATK.OSBoundedGeneratorGap
