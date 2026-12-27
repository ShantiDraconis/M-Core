import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory
namespace ATK.RefutedAnnularRepair
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
/-- Corrected inverse Poincaré: a positive inner radius, not just a finite upper radius,
is required for a two-sided second-moment bound. The weight can be any nonnegative
integrable spectral density, including the Fourier squared modulus. -/
theorem annular_moment (w q : X → ℝ) (r R : ℝ)
    (hr : 0 ≤ r) (hw : Integrable w μ)
    (hqw : Integrable (fun x => q x ^ 2 * w x) μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (ha : ∀ᵐ x ∂μ, w x ≠ 0 → r ≤ q x ∧ q x ≤ R) :
    r ^ 2 * ∫ x, w x ∂μ ≤ ∫ x, q x ^ 2 * w x ∂μ ∧
    ∫ x, q x ^ 2 * w x ∂μ ≤ R ^ 2 * ∫ x, w x ∂μ := by
  have hlo : ∀ᵐ x ∂μ, r ^ 2 * w x ≤ q x ^ 2 * w x := by
    filter_upwards [hn,ha] with x hnx hax
    by_cases hz : w x = 0
    · simp [hz]
    · have h := (hax hz).1
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (q x - r)]) hnx
  have hhi : ∀ᵐ x ∂μ, q x ^ 2 * w x ≤ R ^ 2 * w x := by
    filter_upwards [hn,ha] with x hnx hax
    by_cases hz : w x = 0
    · simp [hz]
    · obtain ⟨h₁,h₂⟩ := hax hz
      have hq : 0 ≤ q x := hr.trans h₁
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (R - q x)]) hnx
  constructor
  · rw [← integral_const_mul]
    exact integral_mono_ae (hw.const_mul _) hqw hlo
  · rw [← integral_const_mul]
    exact integral_mono_ae hqw (hw.const_mul _) hhi
/-- The axial positive part, unlike angular alignment alone, controls the
signed stretching density at every point. -/
theorem axial_positive_part (a d : ℝ) :
    a ^ 2 * d ≤ a ^ 2 * max 0 d :=
  mul_le_mul_of_nonneg_left (le_max_right 0 d) (sq_nonneg a)
/-- Scale-covariant coefficient after correcting the enstrophy exponent. -/
theorem scaled_enstrophy_square (l y : ℝ) :
    (l * y)^2 = l^2 * y^2 := by ring
#print axioms annular_moment
#print axioms axial_positive_part
#print axioms scaled_enstrophy_square
end ATK.RefutedAnnularRepair
