import ATK.XiNegativePressureSubcritical20261231
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact logarithmic shell bounds for the actual entire xi. The analytic
remainder is controlled without requiring an imposed critical-line attractor,
and the coefficient of the logarithmic singularity is the true multiplicity. -/
open Complex Filter Topology Set Metric MeasureTheory
open scoped Real
namespace ATK.XiOrientedMultiplicity
open ATK.ClosedMath.Jensen (xiE)
open ATK.XiAnalitica (analyticAt_xiE)

/-- Every relative multiplicity tolerance can be attained on a sufficiently
small punctured horizontal left neighbourhood; bounds hold at all scales. -/
theorem xi_pressure_shell_bounds {z : ℂ} {m : ℕ} (hm : analyticOrderAt xiE z=m)
    {τ : ℝ} (hτ : 0 < τ) (hτm : τ < (m:ℝ)) :
    ∃ r : ℝ, 0<r ∧ ∀ η : ℝ, 0<η → η<r →
      IntervalIntegrable (fun e => negativePressure xiE (z-(e:ℂ))) volume η r ∧
      ((m:ℝ)-τ)*Real.log (r/η) ≤ ∫ e in η..r, negativePressure xiE (z-(e:ℂ)) ∧
      (∫ e in η..r, negativePressure xiE (z-(e:ℂ))) ≤ ((m:ℝ)+τ)*Real.log (r/η) := by
  have ht := tendsto_leftDetector (analyticAt_xiE z) hm
  have hlo : (m:ℝ)-τ < (m:ℝ) := by linarith
  have hhi : (m:ℝ) < (m:ℝ)+τ := by linarith
  have hdet := ht.eventually (Ioo_mem_nhds hlo hhi)
  obtain ⟨g,hga,hg0,hfac⟩ := local_logDeriv_factor (analyticAt_xiE z) hm
  have hmov : Tendsto (fun e : ℝ => z-(e:ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous fun e : ℝ => z-(e:ℂ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnon : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), xiE (z-(e:ℂ)) ≠ 0 := by
    filter_upwards [hmov.eventually hfac,self_mem_nhdsWithin] with e hfacE he
    have hp : 0<e := he
    have hn : z-(e:ℂ) ≠ z := by
      intro h
      have : (e:ℂ)=0 := by linear_combination -h
      exact hp.ne' (by exact_mod_cast this)
    exact (hfacE hn).2
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hdet.and hnon))
  let r : ℝ := δ/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrd : r<δ := by dsimp [r]; linarith
  refine ⟨r,hr,?_⟩
  intro η hη hηr
  have hηle := hηr.le
  have pointwise : ∀ e∈Icc η r,
      xiE (z-(e:ℂ)) ≠ 0 ∧
      ((m:ℝ)-τ)*e⁻¹ ≤ negativePressure xiE (z-(e:ℂ)) ∧
      negativePressure xiE (z-(e:ℂ)) ≤ ((m:ℝ)+τ)*e⁻¹ := by
    intro e he
    have hep : 0<e := hη.trans_le he.1
    have hed : dist e (0:ℝ)<δ := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hep]
      exact he.2.trans_lt hrd
    obtain ⟨hD,hne⟩ := hnear hed (show e∈Ioi (0:ℝ) from hep)
    have hDlo : (m:ℝ)-τ < -e * (logDeriv xiE (z-(e:ℂ))).re := hD.1
    have hDhi : -e * (logDeriv xiE (z-(e:ℂ))).re < (m:ℝ)+τ := hD.2
    have hsign : 0 ≤ -(logDeriv xiE (z-(e:ℂ))).re := by
      by_contra hn
      have hh : -(logDeriv xiE (z-(e:ℂ))).re < 0 := lt_of_not_ge hn
      have hneg := mul_neg_of_pos_of_neg hep hh
      linarith
    refine ⟨hne,?_⟩
    rw [negativePressure,max_eq_left hsign]
    constructor
    · rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hep).2
      linarith
    · rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hep).2
      linarith
  have hCI : ContinuousOn (fun e : ℝ => negativePressure xiE (z-(e:ℂ))) (uIcc η r) := by
    rw [uIcc_of_le hηle]
    intro e he
    have h1 : ContinuousAt (negativePressure xiE) (z-(e:ℂ)) := by
      unfold negativePressure
      exact (continuous_logDeriv_re (analyticAt_xiE _) (pointwise e he).1).neg.max continuousAt_const
    have h2 : Continuous fun e : ℝ => z-(e:ℂ) := by fun_prop
    exact (h1.comp (f:=fun e : ℝ => z-(e:ℂ)) (x:=e) h2.continuousAt).continuousWithinAt
  have hi : IntervalIntegrable (fun e : ℝ => negativePressure xiE (z-(e:ℂ))) volume η r := hCI.intervalIntegrable
  have hInv : IntervalIntegrable (fun e : ℝ => e⁻¹) volume η r := by
    rw [intervalIntegrable_inv_iff]
    right
    rw [uIcc_of_le hηle]
    intro h
    linarith [h.1]
  have low := intervalIntegral.integral_mono_on hηle (hInv.const_mul ((m:ℝ)-τ)) hi
    (fun e he => (pointwise e he).2.1)
  have high := intervalIntegral.integral_mono_on hηle hi (hInv.const_mul ((m:ℝ)+τ))
    (fun e he => (pointwise e he).2.2)
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hη hr] at low high
  exact ⟨hi,low,high⟩

#print axioms xi_pressure_shell_bounds
end ATK.XiOrientedMultiplicity
