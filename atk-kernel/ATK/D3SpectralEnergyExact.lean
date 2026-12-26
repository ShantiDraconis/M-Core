import ATK.ResidualZetaExact
import ATK.HilbertResidualExact
open MeasureTheory Set Complex
namespace MCore.RH.R0
/-- Exact spectral energy of the original real Báez–Duarte residual, with no
Fourier or Mellin assumptions. This does not assert a uniform approximation rate. -/
theorem residual_carrier_zeta_energy
    {N : ℕ} (c : Fin N → ℝ) :
    ‖concreteNBData.chi - concreteFiniteCombination c‖ ^ 2 =
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ,
          Complex.normSq
            (1 + riemannZeta ((1 / 2 : ℝ) + t * I) *
              concreteDirichletPolynomial c ((1 / 2 : ℝ) + t * I)) /
            ((1 / 4 : ℝ) + t ^ 2) := by
  rw [residualCarrier_norm_sq_eq_integral]
  exact residual_mellin_plancherel_unconditional c
#print axioms residual_carrier_zeta_energy
end MCore.RH.R0
