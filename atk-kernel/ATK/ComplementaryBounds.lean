import ATK.ComplementaryDynamics
namespace ATK.ComplementaryBounds
open ATK.ComplementaryDynamics

theorem inhabited : ∃ x w : ℝ, 0 ≤ x ∧ 0 ≤ w ∧ x+w=1 :=
  ⟨0,1,by norm_num,by norm_num,by norm_num⟩

theorem exact_bounds (a x w : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : 0 ≤ x) (hw : 0 ≤ w) (h : x+w=1) :
    a ≤ (step a (x,w)).1 ∧ (step a (x,w)).1 ≤ 1 ∧
    0 ≤ (step a (x,w)).2 ∧ (step a (x,w)).2 ≤ 1-a := by
  have hw1 : w ≤ 1 := by linarith
  have h1 := mul_nonneg (sub_nonneg.mpr ha1) hx
  have h2 := mul_nonneg (sub_nonneg.mpr ha1) hw
  have h3 := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hw1)
  simp only [step]
  constructor
  · nlinarith
  constructor
  · nlinarith
  exact ⟨h2, by nlinarith⟩

theorem exact_transfer (a x w : ℝ) :
    (step a (x,w)).1-x = w-(step a (x,w)).2 := by
  simp [step]
  ring

theorem equilibrium_bound (x w : ℝ) (h : x+w=1) :
    x*w ≤ 1/4 := by
  nlinarith [sq_nonneg (x-w), congrArg (fun z : ℝ => z^2) h]

theorem equilibrium_exact (x w : ℝ) (h : x+w=1) :
    x*w=1/4 ↔ x=w := by
  constructor
  · intro he
    have hz : (x-w)^2=0 := by
      nlinarith [congrArg (fun z : ℝ => z^2) h]
    have hz' : x-w=0 := by
      exact (pow_eq_zero_iff two_ne_zero).mp hz
    linarith
  · intro he
    have hx : x=1/2 := by linarith
    have hw : w=1/2 := by linarith
    rw [hx,hw]
    norm_num

theorem residual_product (a b w : ℝ) :
    (1-composeRate a b)*w=(1-a)*(1-b)*w := by
  unfold composeRate
  ring

theorem positive_residual_counterexample :
    ∃ a w : ℝ, 0 < a ∧ a < 1 ∧ 0 < w ∧ 0 < (1-a)*w := by
  exact ⟨1/2,1,by norm_num,by norm_num,by norm_num,by norm_num⟩

end ATK.ComplementaryBounds
#print axioms ATK.ComplementaryBounds.inhabited
#print axioms ATK.ComplementaryBounds.exact_bounds
#print axioms ATK.ComplementaryBounds.exact_transfer
#print axioms ATK.ComplementaryBounds.equilibrium_bound
#print axioms ATK.ComplementaryBounds.equilibrium_exact
#print axioms ATK.ComplementaryBounds.residual_product
#print axioms ATK.ComplementaryBounds.positive_residual_counterexample
