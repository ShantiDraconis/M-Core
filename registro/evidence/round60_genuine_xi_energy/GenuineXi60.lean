import EnergySymmetry60
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace ATK.BaseRiemannXi
-- Identical original definition & functional equation from BaseRiemannXi.lean.
noncomputable def riemannXi (s : ℂ) : ℂ := s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  unfold riemannXi
  rw [completedRiemannZeta₀_one_sub]
  ring
end ATK.BaseRiemannXi

namespace RFEnergy60
open ATK.BaseRiemannXi
theorem row2321_genuine (T : ℝ) :
    ∀ σ, 0 < σ → σ < 1 →
      EnergyFunctional riemannXi T σ = EnergyFunctional riemannXi T (1-σ) :=
  original_2321 riemannXi (fun s => (riemannXi_one_sub s).symm) T

theorem xi_energy_symmetry_all (T σ : ℝ) :
    EnergyFunctional riemannXi T σ = EnergyFunctional riemannXi T (1-σ) :=
  energy_symmetry riemannXi (fun s => (riemannXi_one_sub s).symm) T σ

theorem EnergyDerivZeroAtHalf (T : ℝ) :
    deriv (EnergyFunctional riemannXi T) (1/2 : ℝ) = 0 :=
  center_derivative_zero _ (xi_energy_symmetry_all T)

theorem xi_energy_curvature_symmetry (T σ : ℝ) :
    deriv (deriv (EnergyFunctional riemannXi T)) σ =
      deriv (deriv (EnergyFunctional riemannXi T)) (1-σ) :=
  second_derivative_reflection _ (xi_energy_symmetry_all T) σ

#print axioms EnergyDerivZeroAtHalf
#print axioms xi_energy_curvature_symmetry
#print axioms ATK.BaseRiemannXi.riemannXi_one_sub
#print axioms row2321_genuine
#print axioms xi_energy_symmetry_all
end RFEnergy60
