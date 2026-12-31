import ATK.BLEulerMaclaurin
namespace ATK.BLEulerMaclaurin
open Complex

/-- Exact denominator margin on any compact sub-strip; no fixed
critical-line parameter is used. -/
theorem etaFactor_lower_margin {s : ℂ} :
    (2 : ℝ) ^ (1-s.re) - 1 ≤ ‖etaFactor s‖ := by
  have h := abs_norm_sub_norm_le ((2 : ℂ)^(1-s)) (1:ℂ)
  change |‖((2:ℝ):ℂ)^(1-s)‖-‖(1:ℂ)‖| ≤ _ at h
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num),norm_one,sub_re,one_re] at h
  calc _ ≤ |(2:ℝ)^(1-s.re)-1| := le_abs_self _
       _ ≤ _ := by simpa [etaFactor,norm_sub_rev] using h

theorem etaFactor_uniform_margin {s : ℂ} {b : ℝ} (hs : s.re ≤ b) (hb : b < 1) :
    0 < (2:ℝ)^(1-b)-1 ∧ (2:ℝ)^(1-b)-1 ≤ ‖etaFactor s‖ := by
  constructor
  · have h := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (show 0<1-b by linarith)
    linarith
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show 1-b ≤ 1-s.re by linarith)
    linarith [etaFactor_lower_margin (s:=s)]

/-- A uniform, explicit tail radius over all variable parameters in a
bounded rectangle. It retains the lower and upper real-part bounds
and height simultaneously. -/
theorem etaTailBudget_uniform (N : ℕ) {s : ℂ} {a b T : ℝ}
    (ha : 0<a) (hs : a≤s.re) (hb : s.re≤b) (ht : |s.im|≤T) :
    etaTailBudget N s ≤ (b+T)*((2*N+1:ℕ):ℝ)^(-a)/a := by
  have hs0 : 0<s.re := ha.trans_le hs
  have hn : ‖s‖ ≤ b+T := by
    calc _ ≤ |s.re|+|s.im| := Complex.norm_le_abs_re_add_abs_im _
         _ ≤ _ := by rw [abs_of_pos hs0]; linarith
  have hN : (1:ℝ)≤((2*N+1:ℕ):ℝ) := by exact_mod_cast (show 1≤2*N+1 by omega)
  have hp := Real.rpow_le_rpow_of_exponent_le hN (show -s.re≤-a by linarith)
  have hbn : 0≤b+T := (norm_nonneg _).trans hn
  unfold etaTailBudget
  exact div_le_div₀ (by positivity)
    (mul_le_mul hn hp (by positivity) hbn) ha hs

noncomputable def etaQuotient (N : ℕ) (s : ℂ) : ℂ := etaPaired N s / etaFactor s

/-- Rigorous uniform error of the reconstructed zeta value. This lets
all finite computations of real, complex and fractional parameters
reuse one certified error budget. -/
theorem zeta_etaQuotient_uniform (N : ℕ) (hN : 1≤N)
    {s : ℂ} {a b T : ℝ} (ha : 0<a) (hs : a≤s.re) (hb : s.re≤b)
    (hb1 : b<1) (ht : |s.im|≤T) :
    ‖riemannZeta s-etaQuotient N s‖ ≤
      ((b+T)*((2*N+1:ℕ):ℝ)^(-a)/a) / ((2:ℝ)^(1-b)-1) := by
  have hs0 := ha.trans_le hs
  have hs1 := hb.trans_lt hb1
  have hsne : s≠1 := by intro he; rw [he,one_re] at hs1; exact (lt_irrefl _ hs1)
  have hf := etaFactor_ne_zero_of_strip hs1
  have hmargin := etaFactor_uniform_margin hb hb1
  have htail := etaPaired_tail_bound_next hs0 hsne N hN
  have hbudget := etaTailBudget_uniform N ha hs hb ht
  change ‖etaFactor s*riemannZeta s-etaPaired N s‖ ≤ etaTailBudget N s at htail
  have he : riemannZeta s-etaQuotient N s =
      (etaFactor s*riemannZeta s-etaPaired N s)/etaFactor s := by
    unfold etaQuotient
    field_simp [hf]
  rw [he,norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans (htail.trans hbudget))
    (htail.trans hbudget) hmargin.1 hmargin.2

#print axioms etaFactor_lower_margin
#print axioms etaFactor_uniform_margin
#print axioms etaTailBudget_uniform
#print axioms zeta_etaQuotient_uniform
end ATK.BLEulerMaclaurin
