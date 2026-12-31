import ATK.XiNegativePressureLp20261231
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Below the exact exponent threshold, the native negative oriented pressure
is locally integrable even at actual zeros. This proof makes no RH assumption. -/
open Complex Filter Topology Set Metric MeasureTheory
open scoped Real
namespace ATK.XiOrientedMultiplicity
open ATK.ClosedMath.Jensen (xiE)
open ATK.XiAnalitica (analyticAt_xiE differentiable_xiE)

theorem horizontalPressure_measurable (t : ℝ) : Measurable (horizontalPressure t) := by
  have hd : Continuous (deriv xiE) :=
    continuous_iff_continuousAt.mpr fun z => (analyticAt_xiE z).deriv.continuousAt
  have hD : Measurable (fun q : ℂ => deriv xiE q / xiE q) :=
    hd.measurable.div differentiable_xiE.continuous.measurable
  have hL : Measurable (fun q : ℂ => (logDeriv xiE q).re) := by
    simpa only [logDeriv_apply, Function.comp_def] using Complex.continuous_re.measurable.comp hD
  have hN : Measurable (negativePressure xiE) := by
    unfold negativePressure
    exact hL.neg.max measurable_const
  have ht : Continuous fun σ : ℝ => (σ:ℂ)+(t:ℂ)*I := by fun_prop
  exact hN.comp ht.measurable

theorem horizontalPressure_local_upper (t β : ℝ) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧
      ∀ e : ℝ, 0<e → e<r →
      horizontalPressure t (β-e) ≤ C/e ∧ horizontalPressure t (β+e) ≤ C/e := by
  let z : ℂ := (β:ℂ)+(t:ℂ)*I
  obtain ⟨m,_,hL,hR,_⟩ := xi_oriented_detector z
  let C : ℝ := (m:ℝ)+1
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hC : 0<C := by dsimp [C]; linarith
  have hlt : (m:ℝ)<C := by dsimp [C]; linarith
  have hgt : -C<(m:ℝ) := by dsimp [C]; linarith
  have hl := hL.eventually (Iio_mem_nhds hlt)
  have hr := hR.eventually (Ioi_mem_nhds hgt)
  obtain ⟨r,hr0,hnear⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hl.and hr))
  refine ⟨r,C,hr0,hC,?_⟩
  intro e he her
  have hd : dist e (0:ℝ)<r := by rw [Real.dist_eq,sub_zero,abs_of_pos he]; exact her
  obtain ⟨hleft,hright⟩ := hnear hd (show e∈Ioi (0:ℝ) from he)
  have hzm : z-(e:ℂ) = ((β-e:ℝ):ℂ)+(t:ℂ)*I := by
    dsimp [z]; push_cast; ring
  have hzp : z+(e:ℂ) = ((β+e:ℝ):ℂ)+(t:ℂ)*I := by
    dsimp [z]; push_cast; ring
  unfold leftDetector at hleft
  unfold rightDetector at hright
  constructor
  · unfold horizontalPressure negativePressure
    rw [← hzm]
    apply max_le
    · apply (le_div_iff₀ he).2
      linarith
    · positivity
  · unfold horizontalPressure negativePressure
    rw [← hzp]
    apply max_le
    · apply (le_div_iff₀ he).2
      linarith
    · positivity

/-- Every horizontal coordinate has an actual two-sided integrable
neighbourhood for p in (0,1), regardless of whether xi vanishes there. -/
theorem horizontalPressure_subcritical_local {p : ℝ} (hp0 : 0<p) (hp1 : p<1)
    (t β : ℝ) :
    ∃ r : ℝ, 0<r ∧
      IntervalIntegrable (fun σ => horizontalPressure t σ ^ p) volume (β-r) (β+r) := by
  obtain ⟨r,C,hr,hC,hupper⟩ := horizontalPressure_local_upper t β
  refine ⟨r,hr,?_⟩
  have hmj : IntervalIntegrable (fun e : ℝ => C^p * e^(-p)) volume 0 r := by
    have h : IntervalIntegrable (fun e : ℝ => e^(-p)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -p)
    exact h.const_mul (C^p)
  have hleft : IntervalIntegrable (fun σ : ℝ => C^p * (β-σ)^(-p))
      volume (β-r) β := by
    simpa using (hmj.comp_sub_left β).symm
  have hright : IntervalIntegrable (fun σ : ℝ => C^p * (σ-β)^(-p))
      volume β (β+r) := by
    simpa [add_comm] using hmj.comp_sub_right β
  have hm : Measurable (fun σ => horizontalPressure t σ ^ p) :=
    (Real.continuous_rpow_const hp0.le).measurable.comp (horizontalPressure_measurable t)
  have hbound {e σ : ℝ} (he : 0<e) (h : horizontalPressure t σ ≤ C/e) :
      ‖horizontalPressure t σ ^ p‖ ≤ C^p * e^(-p) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (horizontalPressure_nonneg _ _) _)]
    calc
      _ ≤ (C/e)^p := Real.rpow_le_rpow (horizontalPressure_nonneg _ _) h hp0.le
      _ = _ := by rw [Real.div_rpow hC.le he.le,Real.rpow_neg he.le]; ring
  have hβl : β-r ≤ β := by linarith
  have hβr : β ≤ β+r := by linarith
  have hli := (intervalIntegrable_iff_integrableOn_Ioo_of_le hβl
      (by finiteness) (by finiteness)).mp hleft
  have hri := (intervalIntegrable_iff_integrableOn_Ioo_of_le hβr
      (by finiteness) (by finiteness)).mp hright
  have hil : IntegrableOn (fun σ => horizontalPressure t σ ^ p) (Ioo (β-r) β) := by
    refine hli.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    have he : 0<β-σ := by linarith [hσ.2]
    have her : β-σ<r := by linarith [hσ.1]
    have h := (hupper _ he her).1
    rw [show β-(β-σ)=σ by ring] at h
    exact hbound he h
  have hir : IntegrableOn (fun σ => horizontalPressure t σ ^ p) (Ioo β (β+r)) := by
    refine hri.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    have he : 0<σ-β := by linarith [hσ.1]
    have her : σ-β<r := by linarith [hσ.2]
    have h := (hupper _ he her).2
    rw [show β+(σ-β)=σ by ring] at h
    exact hbound he h
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hβl
    (by finiteness) (by finiteness)).mpr hil).trans
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hβr
    (by finiteness) (by finiteness)).mpr hir)

theorem horizontalPressure_subcritical_all {p : ℝ} (hp0 : 0<p) (hp1 : p<1)
    (t a b : ℝ) : IntervalIntegrable (fun σ => horizontalPressure t σ ^ p) volume a b := by
  have hl : LocallyIntegrableOn (fun σ => horizontalPressure t σ ^ p) (univ : Set ℝ) := by
    intro β _
    obtain ⟨r,hr,hi⟩ := horizontalPressure_subcritical_local hp0 hp1 t β
    have hab : β-r ≤ β+r := by linarith
    refine ⟨Ioo (β-r) (β+r), ?_, ?_⟩
    · rw [nhdsWithin_univ]
      exact Ioo_mem_nhds (by linarith) (by linarith)
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab
      (by finiteness) (by finiteness)).mp hi
  rw [intervalIntegrable_iff]
  exact (hl.integrableOn_compact_subset (subset_univ _) isCompact_uIcc).mono_set uIoc_subset_uIcc

#print axioms horizontalPressure_measurable
#print axioms horizontalPressure_local_upper
#print axioms horizontalPressure_subcritical_local
#print axioms horizontalPressure_subcritical_all
end ATK.XiOrientedMultiplicity
