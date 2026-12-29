import ATK.EMGeral

/-! Exact algebraic zeta estimates extracted from VariacaoArg. -/
open Complex Set Filter Topology Metric
open scoped Real Interval
namespace ATK.ZeroClasses.VariacaoArg

/-! ## 1. `|ζ|` em `Re s ≥ ¼` -/

theorem EM11 (s : ℂ) : ATK.EMGeral.EM 1 1 s = 1 / 2 + 1 / (s - 1) := by
  simp [ATK.EMGeral.EM]
  ring

theorem poch1 (s : ℂ) : ATK.EMGeral.poch s 1 = s := by simp [ATK.EMGeral.poch]

theorem Cb1 : ATK.EMGeral.Cb 1 = 3 / 2 := by
  simp [ATK.EMGeral.Cb, Finset.sum_range_succ, bernoulli_one]
  norm_num

/-- **`|ζ(s)| ≤ ½ + 1/|s − 1| + 6|s|`** em `Re s ≥ ¼`, pela fórmula de Euler–Maclaurin de ordem 1 do kernel. -/
theorem cota_zeta_quarto {s : ℂ} (hs : 1 / 4 ≤ s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖s - 1‖ + 6 * ‖s‖ := by
  have hpos : 0 < s.re := by linarith
  have h := ATK.EMGeral.norm_zeta_sub_EM_le hpos hs1 (N := 1) le_rfl (M := 1) le_rfl
  rw [EM11, poch1, Cb1] at h
  simp only [Nat.factorial_one, Nat.cast_one, div_one, Real.one_rpow, mul_one] at h
  have hσ : s.re + 1 - 1 = s.re := by ring
  rw [hσ] at h
  have hs0 : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  have hEM : ‖(1 / 2 + 1 / (s - 1) : ℂ)‖ ≤ 1 / 2 + 1 / ‖s - 1‖ := by
    calc ‖(1 / 2 + 1 / (s - 1) : ℂ)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
      _ = 1 / 2 + 1 / ‖s - 1‖ := by rw [norm_div, norm_one]; norm_num
  have hr : ‖s‖ * (3 / 2 / s.re) ≤ 6 * ‖s‖ := by
    have : 3 / 2 / s.re ≤ 6 := by rw [div_le_iff₀ hpos]; linarith
    nlinarith [norm_nonneg s]
  have htri : ‖riemannZeta s‖ ≤ ‖(1 / 2 + 1 / (s - 1) : ℂ)‖ +
      ‖riemannZeta s - (1 / 2 + 1 / (s - 1))‖ := by
    have := norm_add_le (1 / 2 + 1 / (s - 1) : ℂ) (riemannZeta s - (1 / 2 + 1 / (s - 1)))
    rwa [add_sub_cancel] at this
  linarith

/-- `Re ζ(s) ≥ 2 − π²/6` em `Re s ≥ 2`. -/
theorem re_zeta_dois {s : ℂ} (hs : 2 ≤ s.re) : 2 - π ^ 2 / 6 ≤ (riemannZeta s).re := by
  have hs1 : 1 < s.re := by linarith
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hs1
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hnorm : ∀ n : ℕ, ‖f n‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    simp only [hf, norm_div, norm_one]
    have e : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_natCast_cpow_of_pos (by omega)]
    have e2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [e2]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have h2 : ((n : ℝ) + 1) ^ (2 : ℝ) ≤ ((n : ℝ) + 1) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le h1 hs
    rw [Real.rpow_two] at h2
    exact one_div_le_one_div_of_le (by positivity) h2
  have hR : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have hsum : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm hR.summable
  have hfs : Summable f := hsum.of_norm
  have hf0 : f 0 = 1 := by simp [hf]
  have htot : ∑' n, ‖f n‖ ≤ Real.pi ^ 2 / 6 := by
    rw [← hR.tsum_eq]
    exact hsum.tsum_le_tsum hnorm hR.summable
  have htail : ∑' n, ‖f (n + 1)‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have h1 := hsum.tsum_eq_zero_add
    rw [hf0, norm_one] at h1
    linarith
  have hs1' : Summable (fun n => ‖f (n + 1)‖) := (summable_nat_add_iff 1).mpr hsum
  have hle : ‖∑' n, f (n + 1)‖ ≤ Real.pi ^ 2 / 6 - 1 := (norm_tsum_le_tsum_norm hs1').trans htail
  have hzeta : riemannZeta s = 1 + ∑' n, f (n + 1) := by
    rw [hz]
    change ∑' n, f n = _
    rw [hfs.tsum_eq_zero_add, hf0]
  rw [hzeta, add_re, one_re]
  have := (abs_le.mp ((Complex.abs_re_le_norm _).trans hle)).1
  linarith

end ATK.ZeroClasses.VariacaoArg

#print axioms ATK.ZeroClasses.VariacaoArg.EM11
#print axioms ATK.ZeroClasses.VariacaoArg.poch1
#print axioms ATK.ZeroClasses.VariacaoArg.Cb1
#print axioms ATK.ZeroClasses.VariacaoArg.cota_zeta_quarto
#print axioms ATK.ZeroClasses.VariacaoArg.re_zeta_dois
