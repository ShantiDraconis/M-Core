import ATK.BurnolHilbertGeneral20261231
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ATK.BurnolHilbertCutoff20261231

open MeasureTheory Filter Topology
namespace ATK.BurnolCutoffOscillatory

noncomputable def osc (w x : ℝ) : ℂ := Complex.exp ((w:ℂ)*Complex.I*(x:ℂ))
noncomputable def moment (w : ℝ) (k : ℕ) : ℂ :=
  ∫ x in (0:ℝ)..1, (x:ℂ)^k * osc w x

theorem osc_norm (w x : ℝ) : ‖osc w x‖ = 1 := by
  simp [osc,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem osc_deriv (w x : ℝ) : HasDerivAt (osc w) (((w:ℂ)*Complex.I)*osc w x) x := by
  have h := Complex.ofRealCLM.hasDerivAt (x:=x)
  unfold osc
  convert (h.const_mul ((w:ℂ)*Complex.I)).cexp using 1 <;> simp <;> ring

theorem moment_norm (w : ℝ) (k : ℕ) : ‖moment w k‖ ≤ 1 / ((k:ℝ)+1) := by
  unfold moment
  calc
    _ ≤ ∫ x in (0:ℝ)..1, ‖(x:ℂ)^k * osc w x‖ := intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = ∫ x in (0:ℝ)..1, x^k := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
      change ‖(x:ℂ)^k * osc w x‖ = x^k
      rw [norm_mul,osc_norm,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    _ = _ := by rw [integral_pow]; simp

/-- Actual finite-cutoff recurrence from integration by parts. -/
theorem moment_succ (w : ℝ) (k : ℕ) :
    ((w:ℂ)*Complex.I)*moment w (k+1) = osc w 1 - ((k+1:ℕ):ℂ)*moment w k := by
  have hu (x : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)^(k+1)) (((k+1:ℕ):ℂ)*(x:ℂ)^k) x := by
    have h := Complex.ofRealCLM.hasDerivAt (x:=x)
    convert h.pow (k+1) using 1 <;> try simp
    funext t
    rfl
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (a:=0) (b:=1) (u:=fun t : ℝ => (t:ℂ)^(k+1)) (v:=osc w)
      (u':=fun t : ℝ => ((k+1:ℕ):ℂ)*(t:ℂ)^k)
      (v':=fun t : ℝ => ((w:ℂ)*Complex.I)*osc w t)
      (fun x _ => (hu x).hasDerivWithinAt) (fun x _ => (osc_deriv w x).hasDerivWithinAt)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold osc; fun_prop)
  simp only [Complex.ofReal_one,one_pow,one_mul,Complex.ofReal_zero,zero_pow (by omega : k+1≠0),zero_mul,sub_zero] at H
  let u : ℂ := (w:ℂ)*Complex.I
  have hL (x : ℝ) : (x:ℂ)^(k+1)*(u*osc w x) = u*((x:ℂ)^(k+1)*osc w x) := by ring
  have hR (x : ℝ) : (((k+1:ℕ):ℂ)*(x:ℂ)^k)*osc w x = ((k+1:ℕ):ℂ)*((x:ℂ)^k*osc w x) := by ring
  change (∫ x in (0:ℝ)..1, (x:ℂ)^(k+1)*(u*osc w x)) = osc w 1 - (∫ x in (0:ℝ)..1, (((k+1:ℕ):ℂ)*(x:ℂ)^k)*osc w x) at H
  simp_rw [hL,hR] at H
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  exact H

theorem moment_zero (w : ℝ) : ((w:ℂ)*Complex.I)*moment w 0 = osc w 1 - 1 := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (f:=osc w) (f':=fun x => ((w:ℂ)*Complex.I)*osc w x)
    (fun x _ => osc_deriv w x)
    (by apply Continuous.intervalIntegrable; unfold osc; fun_prop)
  rw [intervalIntegral.integral_const_mul] at H
  simpa [moment,osc] using H

/-- Uniform in derivative order: every off-height polynomial Gram entry is
bounded by 2/(|γ−δ|L). This concerns the genuine cutoff Fourier integral. -/
theorem moment_oscillatory_bound (w : ℝ) (hw : w≠0) (k : ℕ) :
    ‖moment w k‖ ≤ 2 / |w| := by
  have hp : 0 < |w| := abs_pos.mpr hw
  rw [le_div_iff₀ hp, mul_comm]
  have hn : ‖((w:ℂ)*Complex.I)‖= |w| := by simp [Real.norm_eq_abs]
  rw [←hn,←norm_mul]
  cases k with
  | zero => rw [moment_zero]; exact (norm_sub_le _ _).trans (by rw [osc_norm,norm_one]; norm_num)
  | succ k =>
    rw [moment_succ]
    refine (norm_sub_le _ _).trans ?_
    rw [osc_norm,norm_mul,Complex.norm_natCast]
    have h := mul_le_mul_of_nonneg_left (moment_norm w k) (show 0≤((k+1:ℕ):ℝ) by positivity)
    push_cast at h ⊢
    have hne : (k:ℝ)+1 ≠ 0 := by positivity
    rw [mul_one_div,div_self hne] at h
    linarith

noncomputable def cutoffGram (L γ δ : ℝ) (i j : ℕ) : ℂ := moment ((γ-δ)*L) (i+j)

theorem cutoffGram_off_height (L γ δ : ℝ) (hL : 0<L) (h : γ≠δ) (i j : ℕ) :
    ‖cutoffGram L γ δ i j‖ ≤ 2 / (|γ-δ| * L) := by
  unfold cutoffGram
  have hm := moment_oscillatory_bound ((γ-δ)*L) (mul_ne_zero (sub_ne_zero.mpr h) hL.ne') (i+j)
  simpa [abs_mul,abs_of_pos hL] using hm


/-- Distinct-height cutoff blocks vanish when the cutoff scale tends to
infinity, with all finite multiplicity orders retained. -/
theorem cutoffGram_off_height_limit (γ δ : ℝ) (h : γ≠δ) (i j : ℕ) :
    Tendsto (fun L : ℝ => cutoffGram L γ δ i j) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hb : Tendsto (fun L : ℝ => (2 / |γ-δ|) * L⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0)).const_mul (2 / |γ-δ|)
  have he : ∀ᶠ L : ℝ in atTop, ‖cutoffGram L γ δ i j‖ ≤ (2 / |γ-δ|) * L⁻¹ := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have hc := cutoffGram_off_height L γ δ hL h i j
    simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using hc
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) he hb

#print axioms cutoffGram_off_height_limit

/-- The physical cutoff jet pairing is identified by a real change of
variables; this is a cutoff Fourier Gram, not the exponentially damped Gram. -/
theorem cutoffGram_physical (L γ δ : ℝ) (hL : 0<L) (i j : ℕ) :
    (∫ x in (0:ℝ)..L,
      ((ATK.BurnolHilbertCutoff.logJet L i x * ATK.BurnolHilbertCutoff.logJet L j x : ℝ):ℂ) * osc (γ-δ) x)
      = cutoffGram L γ δ i j := by
  have hs : (Real.sqrt L)^2 = L := Real.sq_sqrt hL.le
  have hsne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hfun : (fun x : ℝ =>
      ((ATK.BurnolHilbertCutoff.logJet L i x * ATK.BurnolHilbertCutoff.logJet L j x : ℝ):ℂ) * osc (γ-δ) x) =
      fun x => ((L : ℂ)⁻¹) * (((x/L:ℝ):ℂ)^(i+j) * osc ((γ-δ)*L) (x/L)) := by
    funext x
    unfold ATK.BurnolHilbertCutoff.logJet osc
    have hreal : (x/L)^i/Real.sqrt L * ((x/L)^j/Real.sqrt L) = L⁻¹*(x/L)^(i+j) := by
      rw [pow_add]
      field_simp [hL.ne',hsne]
      rw [hs]
      ring
    rw [hreal]
    push_cast
    have hscale : (((γ:ℂ)-(δ:ℂ))*(L:ℂ))*Complex.I*((x:ℂ)/(L:ℂ)) = ((γ:ℂ)-(δ:ℂ))*Complex.I*(x:ℂ) := by
      field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne']
    rw [hscale]
    ring
  rw [hfun,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_div (fun x => (x:ℂ)^(i+j)*osc ((γ-δ)*L) x) hL.ne']
  simp only [zero_div,div_self hL.ne',Complex.real_smul]
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hL.ne'),one_mul]
  rfl

#print axioms cutoffGram_physical

#print axioms moment_norm
#print axioms moment_succ
#print axioms moment_zero
#print axioms moment_oscillatory_bound
#print axioms cutoffGram_off_height
end ATK.BurnolCutoffOscillatory
