import Mathlib

/-! Exact finite-dimensional countermodel to an inference from positive
two-step transfer (site reflection) to positive one-step transfer.
Not a refutation of the concrete Wilson link reflection theorem. -/
namespace ATK.OSSiteTransferObstruction

def step (p : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (p*v.1+(1-p)*v.2,(1-p)*v.1+p*v.2)

def dot (v w : ℝ × ℝ) : ℝ := v.1*w.1+v.2*w.2

theorem step_symmetric (p : ℝ) (v w : ℝ × ℝ) :
    dot v (step p w) = dot (step p v) w := by
  simp [dot,step]
  ring

theorem step_preserves_constant (p a : ℝ) :
    step p (a,a) = (a,a) := by
  apply Prod.ext <;> simp [step] <;> ring

theorem step_markov (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (v : ℝ × ℝ) (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2) :
    0 ≤ (step p v).1 ∧ 0 ≤ (step p v).2 := by
  simp only [step]
  constructor
  · exact add_nonneg (mul_nonneg hp h1) (mul_nonneg (sub_nonneg.mpr hp') h2)
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') h1) (mul_nonneg hp h2)

theorem two_step_square (p : ℝ) (v : ℝ × ℝ) :
    dot v (step p (step p v)) = (step p v).1^2+(step p v).2^2 := by
  rw [step_symmetric]
  simp [dot,pow_two]

theorem two_step_nonnegative (p : ℝ) (v : ℝ × ℝ) :
    0 ≤ dot v (step p (step p v)) := by
  rw [two_step_square]
  positivity

theorem odd_mode_eigenvalue (p : ℝ) :
    step p (1,-1) = (2*p-1,-(2*p-1)) := by
  apply Prod.ext <;> simp [step] <;> ring

theorem one_step_negative {p : ℝ} (hp : p < 1/2) :
    dot (1,-1) (step p (1,-1)) < 0 := by
  rw [odd_mode_eigenvalue]
  simp only [dot]
  linarith

/-- Strictly positive transition entries, reversible with a constant
vacuum, and positive two-step form do not imply positivity of T itself. -/
theorem site_does_not_force_link :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      (∀ v, dot v (step p (step p v)) ≥ 0) ∧
      (∀ v w, dot v (step p w) = dot (step p v) w) ∧
      step p (1,1) = (1,1) ∧
      ∃ v, dot v (step p v) < 0 := by
  refine ⟨1/4,by norm_num,by norm_num,two_step_nonnegative _,step_symmetric _,
    step_preserves_constant _ _,(1,-1),one_step_negative (by norm_num)⟩

end ATK.OSSiteTransferObstruction
#print axioms ATK.OSSiteTransferObstruction.step
#print axioms ATK.OSSiteTransferObstruction.dot
#print axioms ATK.OSSiteTransferObstruction.step_symmetric
#print axioms ATK.OSSiteTransferObstruction.step_preserves_constant
#print axioms ATK.OSSiteTransferObstruction.step_markov
#print axioms ATK.OSSiteTransferObstruction.two_step_square
#print axioms ATK.OSSiteTransferObstruction.two_step_nonnegative
#print axioms ATK.OSSiteTransferObstruction.odd_mode_eigenvalue
#print axioms ATK.OSSiteTransferObstruction.one_step_negative
#print axioms ATK.OSSiteTransferObstruction.site_does_not_force_link
