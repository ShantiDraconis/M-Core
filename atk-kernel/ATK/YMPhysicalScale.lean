import Mathlib
namespace ATK.YMPhysicalScale

-- Scalar consequences only; spectral identification and Wilson bounds are separate.
theorem physical_gap {a m c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : c * a ≤ m) : 0 < c ∧ c ≤ m / a :=
  ⟨hc, (le_div_iff₀ ha).2 h⟩

theorem gap_of_exp_bound {T d q : ℝ} (hT : 0 < T)
    (hq : 0 < q) (hq1 : q < 1) (h : Real.exp (-T * d) ≤ q) :
    0 < -Real.log q / T ∧ -Real.log q / T ≤ d := by
  have hl : Real.log q < 0 := Real.log_neg hq hq1
  have hh := Real.log_le_log (Real.exp_pos (-T * d)) h
  rw [Real.log_exp] at hh
  exact ⟨div_pos (by linarith) hT, (div_le_iff₀ hT).2 (by nlinarith)⟩

theorem positive_lattice_gap_insufficient {a : ℝ} (ha : 0 < a) :
    0 < a^2 ∧ a^2 / a = a := by
  refine ⟨by positivity, ?_⟩
  field_simp [ne_of_gt ha]

end ATK.YMPhysicalScale
#print axioms ATK.YMPhysicalScale.physical_gap
#print axioms ATK.YMPhysicalScale.gap_of_exp_bound
#print axioms ATK.YMPhysicalScale.positive_lattice_gap_insufficient

namespace ATK.YMPhysicalScale

/-- The normalized one-step contraction keeps its two genuinely different
boundary cases: exact annihilation (extended positive infinity) and a
strictly positive surviving spectral radius (finite logarithmic rate). -/
noncomputable def exactRate (a q : ℝ) : EReal :=
  if q = 0 then ⊤ else ((-Real.log q / a : ℝ) : EReal)

theorem exactRate_annihilation (a : ℝ) : exactRate a 0 = ⊤ := by
  simp [exactRate]

theorem exactRate_survives (a q : ℝ) (hq : 0 < q) :
    exactRate a q = ((-Real.log q / a : ℝ) : EReal) := by
  simp [exactRate, hq.ne']

/-- The exact logarithmic physical rate, including the killed-excitation
branch, is precisely the one-step exponential comparison. -/
theorem rate_ge_iff_exponential {a q m : ℝ} (ha : 0 < a) (hq : 0 ≤ q) :
    (m : EReal) ≤ exactRate a q ↔ q ≤ Real.exp (-a*m) := by
  rcases eq_or_lt_of_le hq with h | h
  · subst q
    simp [exactRate]
    positivity
  · rw [exactRate_survives a q h, EReal.coe_le_coe_iff, le_div_iff₀ ha]
    rw [← Real.log_le_log_iff h (Real.exp_pos (-a*m)), Real.log_exp]
    constructor <;> intro hh <;> nlinarith

theorem rate_pos_iff {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) :
    0 < exactRate a q ↔ q < 1 := by
  rcases eq_or_lt_of_le hq with h | h
  · subst q
    simp [exactRate]
  · rw [exactRate_survives a q h, ← EReal.coe_zero, EReal.coe_lt_coe_iff,
      div_pos_iff_of_pos_right ha, neg_pos, Real.log_neg_iff h]

/-- No independent logarithmic mass parameter is required on bounded
lattice spacings. A lower linear defect gives a physical mass directly. -/
theorem exp_bound_of_linear_defect {a q c : ℝ}
    (h : c*a ≤ 1-q) : q ≤ Real.exp (-a*c) := by
  have he := Real.add_one_le_exp (-a*c)
  linarith

theorem linear_defect_of_exp_bound {a A q m : ℝ}
    (ha : 0 < a) (hA : a ≤ A) (hm : 0 < m)
    (hq : q ≤ Real.exp (-a*m)) :
    (m/(1+A*m))*a ≤ 1-q := by
  have hAm : 0 ≤ A*m := mul_nonneg (ha.le.trans hA) hm.le
  have ham : 0 < a*m := mul_pos ha hm
  have hE := Real.add_one_le_exp (a*m)
  have hEq : Real.exp (-a*m) = (Real.exp (a*m))⁻¹ := by
    rw [show -a*m = -(a*m) by ring, Real.exp_neg]
  have h_inv : Real.exp (-a*m) ≤ 1/(1+a*m) := by
    rw [hEq, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hfrac : (m/(1+A*m))*a ≤ (a*m)/(1+a*m) := by
    rw [div_mul_eq_mul_div, mul_comm m a]
    exact div_le_div_of_nonneg_left ham.le (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right hA hm.le])
  calc
    _ ≤ (a*m)/(1+a*m) := hfrac
    _ = 1 - 1/(1+a*m) := by field_simp; ring
    _ ≤ 1-q := by linarith

/-- Uniform positive logarithmic physical gap iff the normalized one-step
defect has a strictly positive lower linear coefficient, uniformly in
all cutoffs and volumes in the chosen family. -/
theorem uniform_rate_iff_linear_defect {I : Type*}
    (a q : I → ℝ) (A : ℝ)
    (ha : ∀ i, 0 < a i) (hA : ∀ i, a i ≤ A)
    (hq : ∀ i, 0 ≤ q i) (hAn : 0 ≤ A) :
    (∃ m : ℝ, 0 < m ∧ ∀ i, (m : EReal) ≤ exactRate (a i) (q i)) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ i, c*a i ≤ 1-q i := by
  constructor
  · rintro ⟨m,hm,h⟩
    refine ⟨m/(1+A*m), div_pos hm (by positivity), fun i => ?_⟩
    exact linear_defect_of_exp_bound (ha i) (hA i) hm
      ((rate_ge_iff_exponential (ha i) (hq i)).mp (h i))
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun i => (rate_ge_iff_exponential (ha i) (hq i)).mpr
      (exp_bound_of_linear_defect (h i))⟩

/-- Exact two-sided comparison of the logarithmic and first-order
physical rates for a positive surviving normalized eigenvalue. -/
theorem log_defect_bounds {q : ℝ} (hq : 0 < q) :
    1-q ≤ -Real.log q ∧ -Real.log q ≤ (1-q)/q := by
  have h1 := Real.log_le_sub_one_of_pos hq
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at h2
  refine ⟨by linarith, h2.trans_eq ?_⟩
  field_simp

theorem physical_rate_sandwich {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (1-q)/a ≤ -Real.log q/a ∧ -Real.log q/a ≤ (1-q)/(q*a) := by
  have h := log_defect_bounds hq
  refine ⟨div_le_div_of_nonneg_right h.1 ha.le, ?_⟩
  rw [← div_div]
  exact div_le_div_of_nonneg_right h.2 ha.le

/-- Positive mass at every fixed cutoff is not a uniform physical gap.
The exact lattice contraction exp(-a²) yields rate a, not a positive
constant independent of a. -/
theorem quadratic_decay_exact_rate {a : ℝ} (ha : 0 < a) :
    exactRate a (Real.exp (-a^2)) = (a : EReal) := by
  rw [exactRate_survives a _ (Real.exp_pos _), Real.log_exp]
  congr 1
  field_simp

theorem quadratic_decay_positive {a : ℝ} (ha : 0 < a) :
    0 < exactRate a (Real.exp (-a^2)) := by
  rw [quadratic_decay_exact_rate ha, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact ha

theorem quadratic_decay_no_uniform_rate :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      (m : EReal) ≤ exactRate a (Real.exp (-a^2)) := by
  rintro ⟨m,hm,h⟩
  let a := min (m/2) 1
  have ha : 0 < a := lt_min (by positivity) zero_lt_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have ham : a < m := (min_le_left _ _).trans_lt (by linarith)
  have hh := h a ha ha1
  rw [quadratic_decay_exact_rate ha, EReal.coe_le_coe_iff] at hh
  exact (not_le_of_gt ham) hh

end ATK.YMPhysicalScale

#print axioms ATK.YMPhysicalScale.exactRate_annihilation
#print axioms ATK.YMPhysicalScale.exactRate_survives
#print axioms ATK.YMPhysicalScale.rate_ge_iff_exponential
#print axioms ATK.YMPhysicalScale.rate_pos_iff
#print axioms ATK.YMPhysicalScale.exp_bound_of_linear_defect
#print axioms ATK.YMPhysicalScale.linear_defect_of_exp_bound
#print axioms ATK.YMPhysicalScale.uniform_rate_iff_linear_defect
#print axioms ATK.YMPhysicalScale.log_defect_bounds
#print axioms ATK.YMPhysicalScale.physical_rate_sandwich
#print axioms ATK.YMPhysicalScale.quadratic_decay_exact_rate
#print axioms ATK.YMPhysicalScale.quadratic_decay_positive
#print axioms ATK.YMPhysicalScale.quadratic_decay_no_uniform_rate

namespace ATK.YMPhysicalScale

/-- The whole discrete time-decay family has exactly the one-step
operator-norm threshold. This is not a one-sided approximation to it. -/
theorem rate_iff_all_powers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : E →L[ℂ] E) {a m : ℝ} (ha : 0 < a) :
    (m : EReal) ≤ exactRate a ‖S‖ ↔
    ∀ n : ℕ, ‖S^n‖ ≤ Real.exp (-a*m*n) := by
  rw [rate_ge_iff_exponential ha (norm_nonneg _)]
  constructor
  · intro h n
    cases n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, mul_zero, Real.exp_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n =>
      calc
        ‖S^(n+1)‖ ≤ ‖S‖^(n+1) := norm_pow_le' S (Nat.succ_pos n)
        _ ≤ Real.exp (-a*m)^(n+1) := pow_le_pow_left₀ (norm_nonneg S) h _
        _ = Real.exp (-a*m*(↑(n+1) : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  · intro h
    simpa using h 1

/-- The exact gap bound is attained whenever the one-step norm survives.
If the norm is exactly zero, every finite rate is admissible. -/
theorem surviving_rate_attained {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : E →L[ℂ] E) {a : ℝ} (ha : 0 < a) (hs : 0 < ‖S‖) :
    ∀ n : ℕ, ‖S^n‖ ≤ Real.exp (-a*(-Real.log ‖S‖/a)*n) := by
  apply (rate_iff_all_powers S ha).mp
  rw [exactRate_survives a _ hs]

theorem annihilated_all_rates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : E →L[ℂ] E) {a : ℝ} (ha : 0 < a) (hs : ‖S‖=0) (m : ℝ) :
    ∀ n : ℕ, ‖S^n‖ ≤ Real.exp (-a*m*n) := by
  apply (rate_iff_all_powers S ha).mp
  rw [hs, exactRate_annihilation]
  exact le_top

end ATK.YMPhysicalScale
#print axioms ATK.YMPhysicalScale.rate_iff_all_powers
#print axioms ATK.YMPhysicalScale.surviving_rate_attained
#print axioms ATK.YMPhysicalScale.annihilated_all_rates
