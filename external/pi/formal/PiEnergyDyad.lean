import Mathlib
namespace PiEnergyDyad
theorem critical_witness : (4 : ℤ)*3382^2 ≤ 49*933888 := by norm_num
theorem critical_slack : (49 : ℤ)*933888 - 4*3382^2 = 8816 := by norm_num
theorem reconstruction : (1580 : ℤ)+1802 = 3382 := by norm_num
theorem compensation_witness : ((482 : ℤ)-480)^2 = 4 := by norm_num
theorem amplification_witness : ((1268 : ℤ)+1270)^2 = 6441444 := by norm_num
theorem interaction_upper (s t : ℝ) : 2*s*t ≤ s^2+t^2 := by nlinarith [sq_nonneg (s-t)]
theorem interaction_lower (s t : ℝ) : -(s^2+t^2) ≤ 2*s*t := by nlinarith [sq_nonneg (s+t)]
theorem energy_step (s t δ : ℝ) (h : 2*s*t ≤ δ*(s^2+t^2)) :
    (s+t)^2 ≤ (1+δ)*(s^2+t^2) := by nlinarith
theorem finite_transport (s t C D : ℝ) (hs : |s| ≤ C) (ht : |t| ≤ D) :
    |s+t| ≤ C+D := (abs_add s t).trans (add_le_add hs ht)
theorem bound_normalized (s n : ℝ) (hn : 0 < n) (h : 4*s^2 ≤ 49*n) :
    s^2/n ≤ 49/4 := by
  apply (div_le_iff₀ hn).2
  linarith
end PiEnergyDyad
