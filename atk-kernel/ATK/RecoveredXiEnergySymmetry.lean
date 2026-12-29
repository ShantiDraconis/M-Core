import ATK.BaseRiemannXi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
Exact analytic definitions of the historical Riemann Hypothesis Refutation
Framework (xi as a parameter instead of a postulated constant). The energy
reflection identity follows from the genuine xi functional equation. No
minimum-to-zero implication or RH conclusion is claimed.
-/
namespace ATK.RecoveredXiEnergySymmetry
open Complex Real MeasureTheory
noncomputable section
def weight (T t : ℝ) : ℝ := Real.exp (-(t/T)^2)
def LocalPotential (xi : ℂ → ℂ) (T σ t : ℝ) : ℝ :=
  weight T t * Complex.normSq (xi (σ + t * I))
def EnergyFunctional (xi : ℂ → ℂ) (T σ : ℝ) : ℝ :=
  ∫ t : ℝ, LocalPotential xi T σ t

theorem weight_symmetric (T t : ℝ) : weight T t = weight T (-t) := by
  unfold weight
  rw [neg_div, neg_sq]

theorem potential_symmetry (xi : ℂ → ℂ) (hxi : ∀ s : ℂ, xi s = xi (1-s))
    (T σ t : ℝ) :
    LocalPotential xi T σ t = LocalPotential xi T (1-σ) (-t) := by
  unfold LocalPotential
  rw [← weight_symmetric]
  congr 1
  rw [hxi (σ + t * I)]
  congr 1
  push_cast
  ring

theorem energy_symmetry (xi : ℂ → ℂ) (hxi : ∀ s : ℂ, xi s = xi (1-s))
    (T σ : ℝ) : EnergyFunctional xi T σ = EnergyFunctional xi T (1-σ) := by
  unfold EnergyFunctional
  rw [show (fun t : ℝ => LocalPotential xi T σ t) = fun t => LocalPotential xi T (1-σ) (-t) from funext (potential_symmetry xi hxi T σ)]
  exact integral_neg_eq_self (f := LocalPotential xi T (1-σ)) volume

theorem genuine_energy_symmetry (T σ : ℝ) :
    EnergyFunctional ATK.BaseRiemannXi.riemannXi T σ =
    EnergyFunctional ATK.BaseRiemannXi.riemannXi T (1-σ) :=
  energy_symmetry _ (fun s => (ATK.BaseRiemannXi.riemannXi_one_sub s).symm) T σ

#print axioms weight_symmetric
#print axioms potential_symmetry
#print axioms energy_symmetry
#print axioms genuine_energy_symmetry
end
end ATK.RecoveredXiEnergySymmetry
