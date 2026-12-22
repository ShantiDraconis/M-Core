import ATK.ComplementaryRoot
namespace ATK.BilateralConvergence
def overlap (x y : ℝ) := x*y
def residual (x y : ℝ) := (1-x)*(1-y)
def advance (x y : ℝ) := x+y-x*y
def balance (x y : ℝ) := 1-(x-y)^2
theorem conservation (x y : ℝ) : advance x y + residual x y = 1 := by
  unfold advance residual
  ring
theorem balance_identity (x y : ℝ) : (x-y)^2 + balance x y = 1 := by
  unfold balance
  ring
theorem exclusive_zero (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : x*y=0) (hs : 0 < x+y) :
    (x=0 ∧ 0<y) ∨ (y=0 ∧ 0<x) := by
  rcases mul_eq_zero.mp hp with h | h
  · exact Or.inl ⟨h, by linarith⟩
  · exact Or.inr ⟨h, by linarith⟩
end ATK.BilateralConvergence
#print axioms ATK.BilateralConvergence.conservation
#print axioms ATK.BilateralConvergence.balance_identity
#print axioms ATK.BilateralConvergence.exclusive_zero
