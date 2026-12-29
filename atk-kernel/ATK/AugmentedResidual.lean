import ATK.Termos
namespace ATK.AugmentedResidual
theorem weighted_block_step (r e r' e' a b c d w q u v : ℝ)
    (hr : 0 ≤ r) (he : 0 ≤ e) (hw : 0 < w)
    (hR : r' ≤ a*r+b*e+u)
    (hE : e' ≤ c*r+d*e+v)
    (hA : a+w*c ≤ q) (hD : b+w*d ≤ q*w) :
    r'+w*e' ≤ q*(r+w*e)+u+w*v := by
  have h1 := mul_le_mul_of_nonneg_right hA hr
  have h2 := mul_le_mul_of_nonneg_right hD he
  have h3 := mul_le_mul_of_nonneg_left hE (le_of_lt hw)
  nlinarith
theorem zero_weighted_iff (r e w : ℝ)
    (hr : 0 ≤ r) (he : 0 ≤ e) (hw : 0 < w) :
    r+w*e=0 ↔ r=0 ∧ e=0 := by
  constructor
  · intro h
    have hp := mul_nonneg (le_of_lt hw) he
    have hz : r = 0 := by linarith
    have hwe : w*e=0 := by linarith
    exact ⟨hz, (mul_eq_zero.mp hwe).resolve_left (ne_of_gt hw)⟩
  · rintro ⟨rfl,rfl⟩
    ring
#print axioms weighted_block_step
#print axioms zero_weighted_iff
end ATK.AugmentedResidual
