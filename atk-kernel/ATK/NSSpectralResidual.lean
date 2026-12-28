import ATK.PerelmanNSTemporalResidual
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Exact Hilbert-space spectral residual for the NS-V06 investigation.
The convection cancellation and actual differential identities are explicit
inputs; the residual construction does not prove the required time budget. -/
noncomputable section
open scoped RealInnerProductSpace
namespace ATK.NSSpectralResidual
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def energy (u : V) : ℝ := ‖u‖^2
def gradientEnergy (u Au : V) : ℝ := inner ℝ u Au
def spectralAverage (u Au : V) : ℝ := gradientEnergy u Au / energy u
def spectralResidue (u Au : V) : V := Au - spectralAverage u Au • u

theorem spectralResidue_orthogonal (u Au : V) (hu : u ≠ 0) :
    inner ℝ u (spectralResidue u Au) = 0 := by
  have hE : energy u ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  unfold spectralResidue
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  change gradientEnergy u Au - spectralAverage u Au * energy u = 0
  unfold spectralAverage
  rw [div_mul_cancel₀ _ hE, sub_self]

theorem spectralResidue_norm_sq (u Au : V) (hu : u ≠ 0) :
    ‖spectralResidue u Au‖^2 = ‖Au‖^2 - (gradientEnergy u Au)^2 / energy u := by
  have hE : energy u ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  unfold spectralResidue
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm u Au]
  change ‖Au‖^2 - 2*(spectralAverage u Au*gradientEnergy u Au) +
    (spectralAverage u Au)^2*energy u = _
  unfold spectralAverage
  field_simp
  <;> ring

theorem convective_cancellation (u Au N : V)
    (hN : inner ℝ N u = 0) :
    -inner ℝ N Au = -inner ℝ N (spectralResidue u Au) := by
  simp [spectralResidue, inner_sub_right, real_inner_smul_right, hN]

theorem projected_young (u Au N : V) (ν : ℝ) (hν : 0 < ν)
    (hN : inner ℝ N u = 0) :
    |-inner ℝ N Au| ≤ ν*‖spectralResidue u Au‖^2 + ‖N‖^2/(4*ν) := by
  rw [convective_cancellation u Au N hN, abs_neg]
  have hc : |inner ℝ N (spectralResidue u Au)| ≤ ‖N‖*‖spectralResidue u Au‖ :=
    abs_real_inner_le_norm N (spectralResidue u Au)
  apply hc.trans
  have hd : 0 < 4*ν := by positivity
  have hs := sq_nonneg (2*ν*‖spectralResidue u Au‖-‖N‖)
  apply (le_div_iff₀ hd).mp (show ‖N‖*‖spectralResidue u Au‖ ≤
      ((4*ν)*(ν*‖spectralResidue u Au‖^2)+‖N‖^2)/(4*ν) by
    rw [le_div_iff₀ hd]
    nlinarith only [hs]) |> fun h => ?_
  have he : ((4*ν)*(ν*‖spectralResidue u Au‖^2)+‖N‖^2)/(4*ν) =
      ν*‖spectralResidue u Au‖^2 + ‖N‖^2/(4*ν) := by
    field_simp
  exact (le_div_iff₀ hd).mpr h |> fun hh => he ▸ hh

theorem minimal_rho_factor (s k y : ℝ) (hk : 0 < k) (hy : 0 < y) :
    max (s-k) 0/y = (k/y)*max (max s 0/k-1) 0 := by
  by_cases hs : s ≤ 0
  · rw [max_eq_right (by linarith : s-k ≤ 0), max_eq_right hs]
    simp
  · rw [max_eq_left (le_of_not_ge hs)]
    by_cases hsk : s ≤ k
    · rw [max_eq_right (sub_nonpos.mpr hsk),
        max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hk).mpr (by simpa using hsk)))]
      simp
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hsk)),
        max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hk).mpr (by simpa using le_of_not_ge hsk)))]
      field_simp

theorem rho_waste_nonneg (ρ : ℝ) :
    0 ≤ ρ^2/4 - max (ρ-1) 0 := by
  by_cases h : ρ≤1
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith [sq_nonneg ρ]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    nlinarith [sq_nonneg (ρ-2)]

theorem rho_waste_exact (ρ : ℝ) (h : 1 ≤ ρ) :
    ρ^2/4 - max (ρ-1) 0 = (ρ-2)^2/4 := by
  rw [max_eq_left (sub_nonneg.mpr h)]
  ring

/-- Actual differential quotient algebra, conditional only on the energy
and enstrophy derivative identities of the supplied trajectory. -/
theorem spectralQuotient_derivative (E y : ℝ → ℝ) (t ν z s : ℝ)
    (hE : E t ≠ 0) (hEd : HasDerivAt E (-2*ν*y t) t)
    (hyd : HasDerivAt y (2*(s-ν*z)) t) :
    HasDerivAt (fun a => y a/E a)
      (2/E t*(s-ν*(z-(y t)^2/E t))) t := by
  have h := hyd.div hEd hE
  convert h using 1
  field_simp
  <;> ring

theorem spectralQuotient_relative_bound (E y ν z s a : ℝ) (hE : 0 < E)
    (hs : s ≤ ν*(z-y^2/E)+a*y) :
    2/E*(s-ν*(z-y^2/E)) ≤ 2*a*(y/E) := by
  have h := mul_le_mul_of_nonneg_left
    (show s-ν*(z-y^2/E) ≤ a*y by linarith) (by positivity : 0 ≤ 2/E)
  convert h using 1 <;> ring

theorem spectralQuotient_young (u Au N : V) (ν : ℝ)
    (hu : u ≠ 0) (hν : 0 < ν) (hN : inner ℝ N u = 0) :
    -inner ℝ N Au ≤ ν*(‖Au‖^2-(gradientEnergy u Au)^2/energy u) + ‖N‖^2/(4*ν) := by
  have h := (le_abs_self (-inner ℝ N Au)).trans (projected_young u Au N ν hν hN)
  rwa [spectralResidue_norm_sq u Au hu] at h

end ATK.NSSpectralResidual
#print axioms ATK.NSSpectralResidual.spectralResidue_orthogonal
#print axioms ATK.NSSpectralResidual.spectralResidue_norm_sq
#print axioms ATK.NSSpectralResidual.convective_cancellation
#print axioms ATK.NSSpectralResidual.projected_young
#print axioms ATK.NSSpectralResidual.minimal_rho_factor
#print axioms ATK.NSSpectralResidual.rho_waste_nonneg
#print axioms ATK.NSSpectralResidual.rho_waste_exact

#print axioms ATK.NSSpectralResidual.spectralQuotient_derivative
#print axioms ATK.NSSpectralResidual.spectralQuotient_relative_bound
#print axioms ATK.NSSpectralResidual.spectralQuotient_young
