import Mathlib
namespace PiHaarReconvergence
theorem haar (a b : ℝ) : (a+b)^2+(a-b)^2=2*(a^2+b^2) := by ring
theorem energy (a b : ℝ) : (a+b)^2=2*(a^2+b^2)-(a-b)^2 := by ring
theorem reduction (r : ℝ) : (34638+r)^2 < (34638:ℝ)^2 ↔ r*(r+69276)<0 := by
  constructor <;> intro h <;> nlinarith
theorem perfect (r : ℝ) : 34638+r=0 ↔ r = -34638 := by constructor <;> intro h <;> linarith
theorem witness : (15654:ℤ)+18984=34638 := by norm_num
theorem contrast : ((15654:ℤ)-18984)^2=11088900 := by norm_num
theorem conservation : (1199791044:ℤ)+11088900=2*605439972 := by norm_num
theorem transport (a b C D : ℝ) (ha : |a| ≤ C) (hb : |b| ≤ D) : |a+b| ≤ C+D := by
  calc
    |a+b| ≤ |a|+|b| := abs_add _ _
    _ ≤ C+D := add_le_add ha hb
end PiHaarReconvergence
