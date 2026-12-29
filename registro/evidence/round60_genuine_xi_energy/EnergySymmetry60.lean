import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
open Set MeasureTheory Filter
open scoped Topology

namespace RFEnergy60
noncomputable def weight (T t : ℝ) : ℝ := Real.exp (-(t/T)^2)
noncomputable def LocalPotential (xi : ℂ → ℂ) (T σ t : ℝ) : ℝ :=
  weight T t * Complex.normSq (xi (σ + t * Complex.I))
noncomputable def EnergyFunctional (xi : ℂ → ℂ) (T σ : ℝ) : ℝ :=
  ∫ t : ℝ, LocalPotential xi T σ t

theorem weight_even (T t : ℝ) : weight T (-t) = weight T t := by
  unfold weight
  rw [neg_div, neg_sq]

theorem LocalPotential_reflection (xi : ℂ → ℂ)
    (hxi : ∀ s : ℂ, xi s = xi (1-s))
    (T σ t : ℝ) :
    LocalPotential xi T σ t = LocalPotential xi T (1-σ) (-t) := by
  unfold LocalPotential
  rw [weight_even]
  have he : (1-( (σ:ℂ) + (t:ℂ)*Complex.I)) =
      ((1-σ:ℝ):ℂ) + ((-t:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [← he, ← hxi]

theorem energy_symmetry (xi : ℂ → ℂ)
    (hxi : ∀ s : ℂ, xi s = xi (1-s))
    (T σ : ℝ) :
    EnergyFunctional xi T σ = EnergyFunctional xi T (1-σ) := by
  unfold EnergyFunctional
  calc
    (∫ t : ℝ, LocalPotential xi T σ t) =
        ∫ t : ℝ, LocalPotential xi T (1-σ) (-t) :=
      integral_congr_ae (Filter.Eventually.of_forall (LocalPotential_reflection xi hxi T σ))
    _ = ∫ t : ℝ, LocalPotential xi T (1-σ) t :=
      integral_neg_eq_self _ volume

theorem original_2321 (xi : ℂ → ℂ)
    (hxi : ∀ s : ℂ, xi s = xi (1-s)) (T : ℝ) :
    ∀ σ, 0 < σ → σ < 1 → EnergyFunctional xi T σ = EnergyFunctional xi T (1-σ) :=
  fun σ _ _ => energy_symmetry xi hxi T σ

theorem first_derivative_reflection (f : ℝ → ℝ)
    (hs : ∀ x, f x = f (1-x)) (x : ℝ) :
    deriv f x = -deriv f (1-x) := by
  have he : f = fun t => f (1-t) := funext hs
  calc
    deriv f x = deriv (fun t => f (1-t)) x := congrArg (fun g => deriv g x) he
    _ = -deriv f (1-x) := deriv_comp_const_sub f 1 x

theorem center_derivative_zero (f : ℝ → ℝ)
    (hs : ∀ x, f x = f (1-x)) :
    deriv f (1/2:ℝ) = 0 := by
  have h := first_derivative_reflection f hs (1/2)
  have hmid : (1:ℝ)-1/2 = 1/2 := by norm_num
  rw [hmid] at h
  linarith

theorem second_derivative_reflection (f : ℝ → ℝ)
    (hs : ∀ x, f x = f (1-x)) (x : ℝ) :
    deriv (deriv f) x = deriv (deriv f) (1-x) := by
  have he : deriv f = fun t => -deriv f (1-t) := funext (first_derivative_reflection f hs)
  calc
    deriv (deriv f) x = deriv (fun t => -deriv f (1-t)) x :=
      congrArg (fun g => deriv g x) he
    _ = deriv (deriv f) (1-x) := by
      rw [show (fun t => -deriv f (1-t)) = -(fun t => deriv f (1-t)) from rfl,
        deriv.neg, deriv_comp_const_sub,neg_neg]

#print axioms first_derivative_reflection
#print axioms center_derivative_zero
#print axioms second_derivative_reflection
#print axioms weight_even
#print axioms LocalPotential_reflection
#print axioms energy_symmetry
#print axioms original_2321
end RFEnergy60
