import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Filter Topology
open MeasureTheory
namespace ATK.BurnolSpectralRemainder
noncomputable def quotient (V : ℝ → ℂ) (ε y : ℝ) : ℂ :=
  (V y - V 0) / ((ε : ℂ) + (y : ℂ) * Complex.I)

theorem denom_ge (ε y : ℝ) :
    |y| ≤ ‖((ε : ℂ) + (y : ℂ) * Complex.I)‖ := by
  simpa using Complex.abs_im_le_norm ((ε : ℂ) + (y : ℂ) * Complex.I)

theorem remainder_norm_bound (V : ℝ → ℂ) (L : ℝ)
    (hL : 0 ≤ L) (hV : ∀ y, ‖V y‖ ≤ 1)
    (hLip : ∀ y, |y| ≤ 1 → ‖V y - V 0‖ ≤ L * |y|)
    {ε : ℝ} (y : ℝ) (hne : ε ≠ 0 ∨ y ≠ 0) :
    ‖quotient V ε y‖ ^ 2 ≤ (8 + 2 * L^2) / (1 + y^2) := by
  have hd : 0 < ‖((ε : ℂ) + (y : ℂ) * Complex.I)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    rcases hne with he | hy
    · exact he (by simpa using congrArg Complex.re hz)
    · exact hy (by simpa using congrArg Complex.im hz)
  have hge := denom_ge ε y
  have hden : 0 < 1 + y^2 := by positivity
  rw [le_div_iff₀ hden]
  by_cases hy : |y| ≤ 1
  · have hb : ‖quotient V ε y‖ ≤ L := by
      unfold quotient
      rw [norm_div, div_le_iff₀ hd]
      exact (hLip y hy).trans (mul_le_mul_of_nonneg_left hge hL)
    have hsq : ‖quotient V ε y‖ ^ 2 ≤ L ^ 2 := by
      nlinarith [norm_nonneg (quotient V ε y)]
    have habs := sq_abs y
    have hysq : y ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg y]
    calc
      ‖quotient V ε y‖ ^ 2 * (1+y^2) ≤ L^2 * (1+y^2) :=
        mul_le_mul_of_nonneg_right hsq hden.le
      _ ≤ L^2 * 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)
      _ ≤ 8 + 2*L^2 := by linarith
  · have hy' : 1 < |y| := lt_of_not_ge hy
    have habs : 0 < |y| := by linarith
    have hb : ‖quotient V ε y‖ ≤ 2 / |y| := by
      unfold quotient
      rw [norm_div, div_le_div_iff₀ hd habs]
      have hn : ‖V y - V 0‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hV y, hV 0])
      calc
        ‖V y - V 0‖ * |y| ≤ 2 * |y| := mul_le_mul_of_nonneg_right hn habs.le
        _ ≤ 2 * ‖((ε : ℂ) + (y : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left hge (by norm_num)
    have hprod := (le_div_iff₀ habs).mp hb
    have hq := norm_nonneg (quotient V ε y)
    have hs : (‖quotient V ε y‖ * |y|)^2 ≤ 4 := by
      nlinarith [mul_nonneg hq habs.le]
    have hsy : 1 ≤ y^2 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [mul_pow, sq_abs] at hs
    calc
      ‖quotient V ε y‖ ^ 2 * (1+y^2) ≤ ‖quotient V ε y‖ ^ 2 * (2*y^2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ 8 := by linarith
      _ ≤ 8 + 2*L^2 := by nlinarith [sq_nonneg L]
theorem envelope_integrable (L : ℝ) :
    Integrable (fun y : ℝ => (8 + 2 * L^2) / (1 + y^2)) := by
  simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq.const_mul (8 + 2*L^2))

theorem remainder_sq_integrable (V : ℝ → ℂ) (L : ℝ)
    (hL : 0 ≤ L) (hV : ∀ y, ‖V y‖ ≤ 1)
    (hLip : ∀ y, |y| ≤ 1 → ‖V y - V 0‖ ≤ L * |y|)
    (hm : Measurable V) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : ℝ => ‖quotient V ε y‖ ^ 2) := by
  apply (envelope_integrable L).mono'
  · apply Measurable.aestronglyMeasurable
    unfold quotient
    fun_prop
  · filter_upwards [] with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact remainder_norm_bound V L hL hV hLip y (Or.inl hε.ne')

theorem quotient_tendsto (V : ℝ → ℂ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun n => quotient V (e n) y) atTop (𝓝 (quotient V 0 y)) := by
  have h₁ : Tendsto (fun n => ((e n : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    change Tendsto (Complex.ofReal ∘ e) atTop (𝓝 (0 : ℂ))
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp he
  have h₂ := h₁.add_const ((y : ℂ)*Complex.I)
  have hn : (0 : ℂ) + (y : ℂ)*Complex.I ≠ 0 := by
    intro h
    exact hy (by simpa using congrArg Complex.im h)
  exact (tendsto_const_nhds (x := V y - V 0)).div h₂ hn

theorem remainder_l2_convergence (V : ℝ → ℂ) (L : ℝ)
    (hL : 0 ≤ L) (hV : ∀ y, ‖V y‖ ≤ 1)
    (hLip : ∀ y, |y| ≤ 1 → ‖V y - V 0‖ ≤ L * |y|)
    (hm : Measurable V) (e : ℕ → ℝ) (hepos : ∀ n, 0 < e n)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y : ℝ, ‖quotient V (e n) y - quotient V 0 y‖ ^ 2)
      atTop (𝓝 0) := by
  have H : Tendsto (fun n => ∫ y : ℝ, ‖quotient V (e n) y - quotient V 0 y‖ ^ 2)
      atTop (𝓝 (∫ _y : ℝ, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun y : ℝ => 4 * ((8 + 2*L^2)/(1+y^2)))
    · intro n
      apply Measurable.aestronglyMeasurable
      unfold quotient
      fun_prop
    · exact (envelope_integrable L).const_mul 4
    · intro n
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h₁ := remainder_norm_bound V L hL hV hLip y (Or.inl (hepos n).ne')
      have h₂ := remainder_norm_bound V L hL hV hLip y (Or.inr hy : (0 : ℝ) ≠ 0 ∨ y ≠ 0)
      have h₃ := norm_sub_le (quotient V (e n) y) (quotient V 0 y)
      have h₄ : ‖quotient V (e n) y - quotient V 0 y‖ ^ 2 ≤
          (‖quotient V (e n) y‖ + ‖quotient V 0 y‖)^2 := by
        nlinarith [norm_nonneg (quotient V (e n) y - quotient V 0 y),
          norm_nonneg (quotient V (e n) y), norm_nonneg (quotient V 0 y)]
      have := sq_nonneg (‖quotient V (e n) y‖ - ‖quotient V 0 y‖)
      nlinarith
    · filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with y hy
      have hq := quotient_tendsto V e he hy
      simpa using ((hq.sub_const (quotient V 0 y)).norm.pow 2)
  simpa using H

end ATK.BurnolSpectralRemainder
#print axioms ATK.BurnolSpectralRemainder.remainder_l2_convergence
#print axioms ATK.BurnolSpectralRemainder.remainder_norm_bound
#print axioms ATK.BurnolSpectralRemainder.remainder_sq_integrable
