import ATK.ZetaRetangulo
import ATK.RiemannCauchySecant538

open Complex Metric Set
namespace ATK.RiemannOuterDisk539
open ATK.ZetaStrip ATK.ZetaRetangulo

/-- A completely native bound from the certified Mellin representation,
not an Arb enclosure and not an assumed derivative estimate. -/
theorem zeta_norm_bound_of_region {s : ℂ} (hre : (1:ℝ)/4 ≤ s.re)
    (hsep : 1 ≤ ‖s-1‖) (hnorm : ‖s‖ ≤ 3100000000000) :
    ‖riemannZeta s‖ ≤ 10000000000000 := by
  have hpos : 0 < s.re := by linarith
  have hs : s ≠ 0 := by intro he; rw [he, Complex.zero_re] at hpos; exact (lt_irrefl 0) hpos
  have hs1 : s ≠ 1 := by intro he; rw [he, sub_self, norm_zero] at hsep; norm_num at hsep
  have hsn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  have hH : ‖H s‖ ≤ 2 := by
    refine (norm_H_le (s := s)).trans ((Hr_le hpos).trans ?_)
    exact (div_le_iff₀ (by positivity : 0 < 2*s.re)).mpr (by linarith)
  have hi : ‖(1:ℂ)/(s-1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact (div_le_iff₀ (by linarith : 0 < ‖s-1‖)).mpr (by simpa using hsep)
  have he : riemannZeta s = s*((1:ℂ)/(s-1)-H s) := by
    rw [H_eq_zeta hpos hs1]
    field_simp
    ring
  rw [he, norm_mul]
  calc
    ‖s‖ * ‖(1:ℂ)/(s-1)-H s‖ ≤ ‖s‖ * (‖(1:ℂ)/(s-1)‖+‖H s‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ 3100000000000 * (1+2) := mul_le_mul hnorm (add_le_add hi hH) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ ≤ 10000000000000 := by norm_num

/-- Whole quarter-radius disk bound around all 13 actual centers. -/
theorem zeta_outer_disk_bound (c : ℂ) (hre : c.re = 1/2)
    (hlo : 3000000000000 ≤ c.im) (hhi : c.im ≤ 3010000000000) :
    ∀ z ∈ closedBall c (1/4), ‖riemannZeta z‖ ≤ 10000000000000 := by
  intro z hz
  have hr := (Complex.abs_re_le_norm (z-c)).trans (mem_closedBall_iff_norm.mp hz)
  have hi := (Complex.abs_im_le_norm (z-c)).trans (mem_closedBall_iff_norm.mp hz)
  rw [Complex.sub_re, hre, abs_le] at hr
  rw [Complex.sub_im, abs_le] at hi
  have hre0 : (1:ℝ)/4 ≤ z.re := by linarith [hr.1]
  have him0 : 1 ≤ z.im := by linarith [hi.1]
  have hsep : 1 ≤ ‖z-1‖ := by
    have hh := Complex.abs_im_le_norm (z-1)
    rw [Complex.sub_im, Complex.one_im, sub_zero, abs_of_nonneg (by linarith : 0 ≤ z.im)] at hh
    exact him0.trans hh
  have hnorm : ‖z‖ ≤ 3100000000000 := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ z.re),abs_of_nonneg (by linarith : 0 ≤ z.im)]
    linarith [hr.2,hi.2]
  exact zeta_norm_bound_of_region hre0 hsep hnorm

end ATK.RiemannOuterDisk539
#print axioms ATK.RiemannOuterDisk539.zeta_norm_bound_of_region
#print axioms ATK.RiemannOuterDisk539.zeta_outer_disk_bound
