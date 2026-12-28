import ATK.BSDCentralReality

open Complex Finset ATK.AtaqueBSD ATK.PonteModularCurva32

namespace ATK.BSDE32RationalInterval

theorem c32_bounds : (1.1107207345 : ℝ) < c32 ∧ c32 < 1.1107207346 := by
  have hs := Real.sq_sqrt (show 0 ≤ (32 : ℝ) by norm_num)
  have hs0 := Real.sqrt_nonneg (32 : ℝ)
  have hs1 : (5.65685424949 : ℝ) < Real.sqrt 32 := by
    by_contra! h
    have h' := mul_le_mul h h hs0 (show 0 ≤ (5.65685424949 : ℝ) by norm_num)
    nlinarith only [hs, h']
  have hs2 : Real.sqrt 32 < (5.65685424950 : ℝ) := by
    by_contra! h
    have h' := mul_le_mul h h (show 0 ≤ (5.65685424950 : ℝ) by norm_num) hs0
    nlinarith only [hs, h']
  have hpi1 := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d20
  unfold c32
  constructor
  · rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith only [hs2, hpi1]
  · rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith only [hs1, hpi2]

theorem q32_bounds :
    (0.32932152 : ℝ) < Real.exp (-c32) ∧ Real.exp (-c32) < 0.32932153 := by
  have hlo : (0.8951887092 : ℝ) < Real.exp (-0.1107207346) := by
    have h := Real.exp_bound (x := -0.1107207346) (n := 10) (by norm_num) (by decide)
    rw [abs_sub_le_iff] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hhi : Real.exp (-0.1107207345) < (0.8951887094 : ℝ) := by
    have h := Real.exp_bound (x := -0.1107207345) (n := 10) (by norm_num) (by decide)
    rw [abs_sub_le_iff] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h1 : Real.exp (-0.1107207346) < Real.exp (1 - c32) :=
    Real.exp_lt_exp.mpr (by linarith [c32_bounds.2])
  have h2 : Real.exp (1 - c32) < Real.exp (-0.1107207345) :=
    Real.exp_lt_exp.mpr (by linarith [c32_bounds.1])
  have hEq : Real.exp (-c32) = Real.exp (-1) * Real.exp (1 - c32) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hEq]
  constructor
  · have h := mul_lt_mul_of_pos_left (lt_trans hlo h1)
      (Real.exp_pos (-1))
    have h' := mul_lt_mul_of_pos_right Real.exp_neg_one_gt_d9
      (show (0 : ℝ) < 0.8951887092 by norm_num)
    linarith
  · have h := mul_lt_mul_of_pos_left (lt_trans h2 hhi)
      (Real.exp_pos (-1))
    have h' := mul_lt_mul_of_pos_right Real.exp_neg_one_lt_d9
      (show (0 : ℝ) < 0.8951887094 by norm_num)
    linarith

theorem E32_central_rational_interval :
    (0.655499 : ℝ) < (Lcurva32 1).re ∧ (Lcurva32 1).re < 0.655529 := by
  let q := Real.exp (-c32)
  have qlo : (0.32932152 : ℝ) < q := q32_bounds.1
  have qhi : q < (0.32932153 : ℝ) := q32_bounds.2
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q < 1 := by linarith
  have e5 : Real.exp (-(c32 * 5)) = q ^ 5 := by
    rw [show q = Real.exp (-c32) by rfl, ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have e9 : Real.exp (-(c32 * 9)) = q ^ 9 := by
    rw [show q = Real.exp (-c32) by rfl, ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hr := ATK.BSDE32CentralGaussPrefix.E32_central_gauss_enclosure
  rw [e5,e9] at hr
  have ha := (Complex.abs_re_le_norm _).trans hr
  change |(Lcurva32 1 - (2 * (q : ℂ) - 4 / 5 * (q ^ 5 : ℝ) - 2 / 3 * (q ^ 9 : ℝ))).re| ≤
    2 * (q ^ 11 / (1 - q)) at ha
  norm_num [Complex.sub_re, Complex.mul_re, Complex.div_re, Complex.div_im,
    Complex.normSq_ofNat] at ha
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at ha
  have ha' : |(Lcurva32 1).re - (2*q - 4/5*q^5 - 2/3*q^9)| ≤
    2 * (q^11 / (1-q)) := by
    convert ha using 1 <;> ring
  have h5lo : (0.32932152 : ℝ)^5 ≤ q^5 := pow_le_pow_left₀ (by norm_num) qlo.le _
  have h5hi : q^5 ≤ (0.32932153 : ℝ)^5 := pow_le_pow_left₀ q0 qhi.le _
  have h9lo : (0.32932152 : ℝ)^9 ≤ q^9 := pow_le_pow_left₀ (by norm_num) qlo.le _
  have h9hi : q^9 ≤ (0.32932153 : ℝ)^9 := pow_le_pow_left₀ q0 qhi.le _
  have h11hi : q^11 ≤ (0.32932153 : ℝ)^11 := pow_le_pow_left₀ q0 qhi.le _
  have herr : 2 * (q^11 / (1-q)) ≤ 2 * ((0.32932153 : ℝ)^11 / (1-0.32932153)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div₀ (by positivity) h11hi (by linarith [qhi]) (by linarith)
  rw [abs_sub_le_iff] at ha'
  constructor <;> linarith [ha'.1, ha'.2,h5lo,h5hi,h9lo,h9hi,herr,qlo,qhi]

end ATK.BSDE32RationalInterval

#print axioms ATK.BSDE32RationalInterval.c32_bounds
#print axioms ATK.BSDE32RationalInterval.q32_bounds
#print axioms ATK.BSDE32RationalInterval.E32_central_rational_interval
