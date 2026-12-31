import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace ATK.RiemannIConstantObstruction541

/-- The original `I_limit_property` in historical ICore.lean, with complex absolute value
represented by its classical Euclidean norm and the real quotient embedded exactly in ℂ.
No proposed indeterminate is assigned a value. -/
def UniformRatioLimit (I : ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |x| < δ → |y| < δ → y ≠ 0 →
    ∃ v : ℂ, ‖v - I‖ < ε ∧ ((x / y : ℝ) : ℂ) = v

/-- Two exact paths to (0,0), x=0 and x=y, have incompatible quotient values.
The residual between their quotient projections is exactly 1, not a truncated zero. -/
theorem no_uniform_ratio_limit (I : ℂ) : ¬ UniformRatioLimit I := by
  intro h
  obtain ⟨δ,hδ,hinputs⟩ := h (1/4) (by norm_num)
  let y : ℝ := δ/2
  have hy : 0 < y := by dsimp [y]; linarith
  have hyδ : |y| < δ := by rw [abs_of_pos hy]; dsimp [y]; linarith
  obtain ⟨v0,h0,he0⟩ := hinputs 0 y (by simpa using hδ) hyδ hy.ne'
  obtain ⟨v1,h1,he1⟩ := hinputs y y hyδ hyδ hy.ne'
  simp at he0
  rw [div_self hy.ne', Complex.ofReal_one] at he1
  rw [←he0,zero_sub,norm_neg] at h0
  rw [←he1] at h1
  have ht := norm_add_le ((1:ℂ)-I) I
  have ht' : (1:ℝ) ≤ ‖(1:ℂ)-I‖+‖I‖ := by
    simpa only [sub_add_cancel,norm_one] using ht
  linarith

/-- The collapse transfer, even if adopted as a hypothesis, and a noncollapsed value
are equivalent to the absence of anomalous zeros. This isolates, rather than assumes,
the exact logical strength of the old collapse axiom. -/
theorem collapse_gate_iff {I : ℂ} (hI : I ≠ 1) (E : Prop) :
    (E → I = 1) ↔ ¬ E := by
  constructor
  · intro h he; exact hI (h he)
  · intro hn he; exact False.elim (hn he)

/-- The real part of the regularizer is the actual decay parameter. A nonzero
imaginary part alone does not provide damping. -/
theorem gaussian_norm_exact (I : ℂ) (t : ℝ) :
    ‖Complex.exp (-I*(t:ℂ)^2)‖ = Real.exp (-I.re*t^2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re]

theorem pure_imaginary_has_no_damping (I : ℂ) (h : I.re = 0) (t : ℝ) :
    ‖Complex.exp (-I*(t:ℂ)^2)‖ = 1 := by
  rw [gaussian_norm_exact,h]; simp

end ATK.RiemannIConstantObstruction541
#print axioms ATK.RiemannIConstantObstruction541.no_uniform_ratio_limit
#print axioms ATK.RiemannIConstantObstruction541.collapse_gate_iff
#print axioms ATK.RiemannIConstantObstruction541.gaussian_norm_exact
#print axioms ATK.RiemannIConstantObstruction541.pure_imaginary_has_no_damping
