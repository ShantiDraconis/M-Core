import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ATK.ResidualFrontier

namespace ATK.ComplementaryDynamics

def step (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + a * p.2, (1-a)*p.2)

def composeRate (a b : ℝ) : ℝ := a+b-a*b

theorem conservation (a x w : ℝ) :
    (step a (x,w)).1 + (step a (x,w)).2 = x+w := by
  simp [step]
  ring

theorem composition (a b : ℝ) (p : ℝ × ℝ) :
    step b (step a p) = step (composeRate a b) p := by
  rcases p with ⟨x,w⟩
  apply Prod.ext <;> simp [step, composeRate] <;> ring

theorem rate_assoc (a b c : ℝ) :
    composeRate (composeRate a b) c = composeRate a (composeRate b c) := by
  unfold composeRate
  ring

theorem rate_comm (a b : ℝ) : composeRate a b = composeRate b a := by
  unfold composeRate
  ring

theorem rate_zero (a : ℝ) : composeRate a 0 = a := by
  simp [composeRate]

theorem rate_one (a : ℝ) : composeRate a 1 = 1 := by
  unfold composeRate
  ring

theorem residual_nonneg (a w : ℝ) (ha : a ≤ 1) (hw : 0 ≤ w) :
    0 ≤ (step a (0,w)).2 := by
  exact mul_nonneg (sub_nonneg.mpr ha) hw

theorem residual_decreases (a w : ℝ) (ha : 0 ≤ a) (hw : 0 ≤ w) :
    (step a (0,w)).2 ≤ w := by
  change (1-a)*w ≤ w
  nlinarith [mul_nonneg ha hw]

theorem balance (x w : ℝ) (h : x+w=1) (he : x=w) :
    x=1/2 ∧ w=1/2 := by
  constructor <;> linarith

theorem conjugacy (a x : ℝ) :
    1-(x+a*(1-x)) = (1-a)*(1-x) := by ring

theorem zero_one_distinct : (0 : ℝ) ≠ 1 := zero_ne_one

theorem finite_residual (a w : ℝ) (n : ℕ) :
    (1-a)^(n+1)*w = (1-a)*((1-a)^n*w) := by
  rw [pow_succ]
  ring

example : step (1/2) (0,1) = (1/2,1/2) := by
  norm_num [step]

example : step 1 (0,1) = (1,0) := by
  norm_num [step]

end ATK.ComplementaryDynamics

#print axioms ATK.ComplementaryDynamics.conservation
#print axioms ATK.ComplementaryDynamics.composition
#print axioms ATK.ComplementaryDynamics.rate_assoc
#print axioms ATK.ComplementaryDynamics.residual_decreases
#print axioms ATK.ComplementaryDynamics.conjugacy
#print axioms ATK.ComplementaryDynamics.finite_residual
