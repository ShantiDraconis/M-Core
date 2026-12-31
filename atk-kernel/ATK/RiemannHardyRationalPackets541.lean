import ATK.RiemannHardyPhaseError541
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Complex Finset
namespace ATK.RiemannHardyRationalPackets541
open ATK.RiemannHardyPhaseError541
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Winding reduction of an independent logarithm witness; exact integer multiples
of 2πi leave the exponential invariant. -/
theorem log_winding (L : ℂ) (k : ℤ) :
    Complex.exp (L-(k:ℂ)*(2*Real.pi*I)) = Complex.exp L := by
  rw [Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]

noncomputable def polyRe (q : ℝ) : ℝ :=
  ∑ k ∈ range 16, (-1)^k*q^(2*k)/(Nat.factorial (2*k):ℝ)
noncomputable def polyIm (q : ℝ) : ℝ :=
  ∑ k ∈ range 16, (-1)^k*q^(2*k+1)/(Nat.factorial (2*k+1):ℝ)

theorem phaseTaylor_re (q : ℝ) : (phaseTaylor q).re = polyRe q := by
  norm_num [phaseTaylor,polyRe,Finset.sum_range_succ,mul_pow,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im]

theorem phaseTaylor_im (q : ℝ) : (phaseTaylor q).im = polyIm q := by
  norm_num [phaseTaylor,polyIm,Finset.sum_range_succ,mul_pow,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im]

noncomputable def a0 : ℂ := ⟨(2068631090319/147573952589676412928 : ℝ), (-15967950989427/1180591620717411303424 : ℝ)⟩
noncomputable def q0 : ℝ := (105488448859/137438953472 : ℝ)
theorem margin0 : (1/36893488147419103232 : ℝ)+(32516999711979/1180591620717411303424 : ℝ)*((1/274877906944 : ℝ)+2*4^32/(Nat.factorial 32:ℝ)) < (1:ℝ)*(a0 * phaseTaylor q0).re := by
  rw [Complex.mul_re,phaseTaylor_re,phaseTaylor_im]
  norm_num [a0,q0,polyRe,polyIm,Finset.sum_range_succ]
theorem point0 {L : ℂ}
    (hlog : Complex.exp L = Gammaℝ (1/2+(((906747358721131055961020195318583045/302231454903657293676544 : ℝ)):ℂ)*I))
    (hζ : ‖riemannZeta (1/2+(((906747358721131055961020195318583045/302231454903657293676544 : ℝ)):ℂ)*I) - a0‖ ≤ (1/36893488147419103232 : ℝ))
    (hθ : |L.im-q0| ≤ (1/274877906944 : ℝ)) : 0 < (1:ℝ)*hardyZ (906747358721131055961020195318583045/302231454903657293676544 : ℝ) := by
  have he := hardy_taylor_error hlog hζ hθ (by norm_num [q0] : |q0| ≤ 4)
  have hnorm : ‖a0‖ ≤ (32516999711979/1180591620717411303424 : ℝ) := (Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num [a0])
  have hm := (mul_le_mul_of_nonneg_right hnorm (by positivity : 0 ≤ (1/274877906944 : ℝ)+2*4^32/(Nat.factorial 32:ℝ)))
  have hb := abs_le.mp (he.trans (add_le_add le_rfl hm))
  linarith [margin0]

noncomputable def a1 : ℂ := ⟨(-16549048424517/1180591620717411303424 : ℝ), (15967951502201/1180591620717411303424 : ℝ)⟩
noncomputable def q1 : ℝ := (843907618409/1099511627776 : ℝ)
theorem margin1 : (1/36893488147419103232 : ℝ)+(16258499963359/590295810358705651712 : ℝ)*((1/274877906944 : ℝ)+2*4^32/(Nat.factorial 32:ℝ)) < (-1:ℝ)*(a1 * phaseTaylor q1).re := by
  rw [Complex.mul_re,phaseTaylor_re,phaseTaylor_im]
  norm_num [a1,q1,polyRe,polyIm,Finset.sum_range_succ]
theorem point1 {L : ℂ}
    (hlog : Complex.exp L = Gammaℝ (1/2+(((906747358721131055961583145272004357/302231454903657293676544 : ℝ)):ℂ)*I))
    (hζ : ‖riemannZeta (1/2+(((906747358721131055961583145272004357/302231454903657293676544 : ℝ)):ℂ)*I) - a1‖ ≤ (1/36893488147419103232 : ℝ))
    (hθ : |L.im-q1| ≤ (1/274877906944 : ℝ)) : 0 < (-1:ℝ)*hardyZ (906747358721131055961583145272004357/302231454903657293676544 : ℝ) := by
  have he := hardy_taylor_error hlog hζ hθ (by norm_num [q1] : |q1| ≤ 4)
  have hnorm : ‖a1‖ ≤ (16258499963359/590295810358705651712 : ℝ) := (Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num [a1])
  have hm := (mul_le_mul_of_nonneg_right hnorm (by positivity : 0 ≤ (1/274877906944 : ℝ)+2*4^32/(Nat.factorial 32:ℝ)))
  have hb := abs_le.mp (he.trans (add_le_add le_rfl hm))
  linarith [margin1]

noncomputable def a2 : ℂ := ⟨(29029633287503/1180591620717411303424 : ℝ), (-4483103680069/590295810358705651712 : ℝ)⟩
noncomputable def q2 : ℝ := (-3124838169209/1099511627776 : ℝ)
theorem margin2 : (1/36893488147419103232 : ℝ)+(37995840647641/1180591620717411303424 : ℝ)*((1/274877906944 : ℝ)+2*4^32/(Nat.factorial 32:ℝ)) < (-1:ℝ)*(a2 * phaseTaylor q2).re := by
  rw [Complex.mul_re,phaseTaylor_re,phaseTaylor_im]
  norm_num [a2,q2,polyRe,polyIm,Finset.sum_range_succ]
theorem point2 {L : ℂ}
    (hlog : Complex.exp L = Gammaℝ (1/2+(((3626989434884764610955351820077142905/1208925819614629174706176 : ℝ)):ℂ)*I))
    (hζ : ‖riemannZeta (1/2+(((3626989434884764610955351820077142905/1208925819614629174706176 : ℝ)):ℂ)*I) - a2‖ ≤ (1/36893488147419103232 : ℝ))
    (hθ : |L.im-q2| ≤ (1/274877906944 : ℝ)) : 0 < (-1:ℝ)*hardyZ (3626989434884764610955351820077142905/1208925819614629174706176 : ℝ) := by
  have he := hardy_taylor_error hlog hζ hθ (by norm_num [q2] : |q2| ≤ 4)
  have hnorm : ‖a2‖ ≤ (37995840647641/1180591620717411303424 : ℝ) := (Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num [a2])
  have hm := (mul_le_mul_of_nonneg_right hnorm (by positivity : 0 ≤ (1/274877906944 : ℝ)+2*4^32/(Nat.factorial 32:ℝ)))
  have hb := abs_le.mp (he.trans (add_le_add le_rfl hm))
  linarith [margin2]

noncomputable def a3 : ℂ := ⟨(-14514816614707/590295810358705651712 : ℝ), (1120776017325/147573952589676412928 : ℝ)⟩
noncomputable def q3 : ℝ := (-390604767709/137438953472 : ℝ)
theorem margin3 : (1/36893488147419103232 : ℝ)+(18997920684007/590295810358705651712 : ℝ)*((1/274877906944 : ℝ)+2*4^32/(Nat.factorial 32:ℝ)) < (1:ℝ)*(a3 * phaseTaylor q3).re := by
  rw [Complex.mul_re,phaseTaylor_re,phaseTaylor_im]
  norm_num [a3,q3,polyRe,polyIm,Finset.sum_range_succ]
theorem point3 {L : ℂ}
    (hlog : Complex.exp L = Gammaℝ (1/2+(((3626989434884764610957603619890828153/1208925819614629174706176 : ℝ)):ℂ)*I))
    (hζ : ‖riemannZeta (1/2+(((3626989434884764610957603619890828153/1208925819614629174706176 : ℝ)):ℂ)*I) - a3‖ ≤ (1/36893488147419103232 : ℝ))
    (hθ : |L.im-q3| ≤ (1/274877906944 : ℝ)) : 0 < (1:ℝ)*hardyZ (3626989434884764610957603619890828153/1208925819614629174706176 : ℝ) := by
  have he := hardy_taylor_error hlog hζ hθ (by norm_num [q3] : |q3| ≤ 4)
  have hnorm : ‖a3‖ ≤ (18997920684007/590295810358705651712 : ℝ) := (Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num [a3])
  have hm := (mul_le_mul_of_nonneg_right hnorm (by positivity : 0 ≤ (1/274877906944 : ℝ)+2*4^32/(Nat.factorial 32:ℝ)))
  have hb := abs_le.mp (he.trans (add_le_add le_rfl hm))
  linarith [margin3]

end ATK.RiemannHardyRationalPackets541
#print axioms ATK.RiemannHardyRationalPackets541.log_winding
#print axioms ATK.RiemannHardyRationalPackets541.phaseTaylor_re
#print axioms ATK.RiemannHardyRationalPackets541.phaseTaylor_im
#print axioms ATK.RiemannHardyRationalPackets541.margin0
#print axioms ATK.RiemannHardyRationalPackets541.margin1
#print axioms ATK.RiemannHardyRationalPackets541.margin2
#print axioms ATK.RiemannHardyRationalPackets541.margin3
#print axioms ATK.RiemannHardyRationalPackets541.point0
#print axioms ATK.RiemannHardyRationalPackets541.point1
#print axioms ATK.RiemannHardyRationalPackets541.point2
#print axioms ATK.RiemannHardyRationalPackets541.point3
