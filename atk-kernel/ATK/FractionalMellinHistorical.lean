import ATK.ResidualFourierExact
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.LinearCombination
open scoped BigOperators FourierTransform
open MeasureTheory Set Complex Filter Topology Asymptotics
namespace MCore.RH.R0

open MeasureTheory Set
open Complex

theorem rhoIndex_pos (n : ℕ) : 0 < rhoIndex n := by simp [rhoIndex]
/-- The concrete generators are literal dilates of the base generator. -/
theorem rhoRepresentativeC_eq_dilate (n : ℕ) :
    rhoRepresentativeC n =
      fun x => rhoRepresentativeC 0 (((rhoIndex n : ℕ) : ℝ) * x) := by
  funext x
  simp [rhoRepresentativeC, rhoRepresentative, rhoBase, rhoIndex]

/--
Mellin scaling law for the concrete generator family.
This uses only Mathlib's Mellin dilation theorem and the frozen definition
rho_n(x) = fract(1 / ((n+1)x)).
-/
theorem mellin_rhoRepresentativeC_dilate (n : ℕ) (s : ℂ) :
    mellin (rhoRepresentativeC n) s =
      (((rhoIndex n : ℕ) : ℂ) ^ (-s)) *
        mellin (rhoRepresentativeC 0) s := by
  rw [rhoRepresentativeC_eq_dilate n]
  have ha : 0 < (((rhoIndex n : ℕ) : ℝ)) := by
    exact_mod_cast rhoIndex_pos n
  simpa [smul_eq_mul] using
    (mellin_comp_mul_left (rhoRepresentativeC 0) s ha)


end MCore.RH.R0


namespace MCore.RH.R0

open MeasureTheory Set Complex

/-- Complexified raw fractional-part function. -/
noncomputable def fractRepresentativeC (t : ℝ) : ℂ :=
  ((Int.fract t : ℝ) : ℂ)

/-- rho_0 is exactly the inversion pullback of the raw fractional-part function. -/
theorem rhoRepresentativeC_zero_eq_fract_inv :
    rhoRepresentativeC 0 = fun x : ℝ => fractRepresentativeC x⁻¹ := by
  funext x
  simp [rhoRepresentativeC, rhoRepresentative, rhoBase, rhoIndex, fractRepresentativeC]

/-- D1.0: inversion reduces Mellin(rho_0) to Mellin(fract) at the reflected exponent. -/
theorem mellin_rhoBase_reduction (s : ℂ) :
    mellin (rhoRepresentativeC 0) s =
      mellin fractRepresentativeC (-s) := by
  rw [rhoRepresentativeC_zero_eq_fract_inv]
  exact mellin_comp_inv fractRepresentativeC s

/--
The remaining analytic identity after all change-of-variable structure has been removed.
This is the exact D1 producer needed on the critical strip.
-/
def FractionalZetaMellinIdentity : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    mellin fractRepresentativeC (-s) = - riemannZeta s / s

/-- D1 follows immediately from the single fractional-zeta Mellin identity. -/
theorem mellin_rho_base_of_fractionalZeta
    (h : FractionalZetaMellinIdentity)
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (rhoRepresentativeC 0) s = - riemannZeta s / s := by
  rw [mellin_rhoBase_reduction]
  exact h s hs0 hs1


end MCore.RH.R0


namespace MCore.RH.R0

open MeasureTheory Set Complex

/-- D1.3: the near-zero fractional-part Mellin piece is elementary. -/
theorem d1_nearZero_identity
    (s : ℂ) (hs : s.re < 1) :
    (∫ t : ℝ in Ioo 0 1,
      ((t : ℂ) ^ (-s - 1)) * ((Int.fract t : ℝ) : ℂ)) =
      1 / (1 - s) := by
  have heq : (∫ t : ℝ in Ioo 0 1, ((t : ℂ) ^ (-s - 1)) * ((Int.fract t : ℝ) : ℂ)) =
      ∫ t : ℝ in Ioo 0 1, (t : ℂ) ^ (-s) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [Int.fract_eq_self.2 ⟨ht.1.le, ht.2⟩]
    push_cast
    calc
      _ = (t : ℂ) ^ (-s - 1) * (t : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
      _ = _ := by rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne')]; congr 1; ring
  rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [integral_cpow]
  · have hsne : 1 - s ≠ 0 := by
      intro h
      have : s = 1 := (sub_eq_zero.mp h).symm
      subst s
      norm_num at hs
    rw [show -s + 1 = 1 - s by ring]
    simp [Complex.zero_cpow hsne]
  · left
    simp only [neg_re]
    linarith
end MCore.RH.R0


namespace MCore.RH.R0

open MeasureTheory Set Complex Filter Topology

/-- Exact D1.1 target in the certified tree. -/
def TailFormulaRight : Prop :=
  ∀ s : ℂ, 1 < s.re →
    (∫ t : ℝ in Ioi 1,
      ((t : ℂ) ^ (-s - 1)) * ((Int.fract t : ℝ) : ℂ)) =
      1 / (s - 1) - riemannZeta s / s


end MCore.RH.R0


namespace MCore.RH.R0

open Finset Filter MeasureTheory Topology Complex Asymptotics Set

/-- Partial sums of the constant coefficient sequence grow exactly linearly. -/
theorem one_partial_sum_bigO :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, (1 : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
  have hEq :
      (fun n : ℕ => ∑ k ∈ Icc 1 n, (1 : ℝ)) =
        fun n : ℕ => (n : ℝ) := by
    funext n
    simp
  rw [hEq]
  simpa [Real.rpow_one] using (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)

/-- Abel summation representation of zeta by the floor function on Re(s)>1. -/
theorem riemannZeta_eq_floor_integral
    (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s =
      s * ∫ t : ℝ in Ioi 1,
        ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have h := LSeries_eq_mul_integral_of_nonneg
    (fun _ : ℕ => (1 : ℝ))
    (r := (1 : ℝ)) zero_le_one hs
    one_partial_sum_bigO (fun _ => zero_le_one)
  have hL :
      LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s := by
    change LSeries (1 : ℕ → ℂ) s = _
    exact LSeries_one_eq_riemannZeta hs
  simp only [Complex.ofReal_one] at h
  rw [hL] at h
  simpa using h

/-- The floor function is t - fract(t), cast to C. -/
theorem natFloor_cast_eq_sub_fract
    {t : ℝ} (ht : 0 ≤ t) :
    (((⌊t⌋₊ : ℕ) : ℂ)) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
  have hfloor : ((⌊t⌋₊ : ℕ) : ℤ) = ⌊t⌋ := by
    exact Int.natCast_floor_eq_floor ht
  rw [Int.fract]
  push_cast
  have hc : ((⌊t⌋₊ : ℕ) : ℂ) = ((⌊t⌋ : ℤ) : ℂ) := by exact_mod_cast hfloor
  rw [hc]
  ring

/-- D1.1 closed directly from Abel summation. -/
theorem tailFormulaRight_realized : TailFormulaRight := by
  intro s hs
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hs1 : s ≠ 1 := by
    intro h; subst s; norm_num at hs
  have hz := riemannZeta_eq_floor_integral s hs
  have hmain :
      riemannZeta s =
        s * ((∫ t : ℝ in Ioi 1,
          (t : ℂ) ^ (-s)) -
          (∫ t : ℝ in Ioi 1,
            ((t : ℂ) ^ (-s - 1)) * ((Int.fract t : ℝ) : ℂ))) := by
    rw [hz]
    congr 1
    rw [← integral_sub]
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      rw [natFloor_cast_eq_sub_fract ht0.le]
      rw [sub_mul]
      have hpow :
          (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
        calc
          _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [cpow_one]
          _ = _ := by rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht0.ne')]; congr 1; ring
      rw [hpow, show -(s + 1) = -s - 1 by ring]
      ring
    · exact integrableOn_Ioi_cpow_of_lt
        (by simp only [neg_re]; linarith) zero_lt_one
    · have hpow :
          IntegrableOn
            (fun t : ℝ => (t : ℂ) ^ (-s - 1))
            (Ioi 1) :=
        integrableOn_Ioi_cpow_of_lt
          (by simp only [sub_re, neg_re, one_re]; linarith)
          zero_lt_one
      apply Integrable.mono' hpow.norm
      · exact AEStronglyMeasurable.mul
          hpow.aestronglyMeasurable
          ((measurable_id.fract : Measurable (fun x : ℝ => Int.fract x)).complex_ofReal.aestronglyMeasurable.restrict)
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        rw [norm_mul]
        have hfract : ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Int.fract_nonneg t)]
          exact (Int.fract_lt_one t).le
        calc
          ‖(t : ℂ) ^ (-s - 1)‖ * ‖((Int.fract t : ℝ) : ℂ)‖
              ≤ ‖(t : ℂ) ^ (-s - 1)‖ * 1 :=
            mul_le_mul_of_nonneg_left hfract (norm_nonneg _)
          _ = ‖(t : ℂ) ^ (-s - 1)‖ := by ring
  have hpowint :
      (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt
      (by simp only [neg_re]; linarith) zero_lt_one]
    simp only [Complex.ofReal_one, one_cpow, neg_neg]
    rw [show -s + 1 = -(s - 1) by ring]
    change (-1 : ℂ) / (-(s - 1)) = 1 / (s - 1)
    exact neg_div_neg_eq _ _
  rw [hpowint] at hmain
  have := hmain
  field_simp [hs0, hs1] at this ⊢
  linear_combination this


end MCore.RH.R0


namespace MCore.RH.R0

open Complex Set Filter Topology

/-- Riemann zeta with its simple pole at 1 removed. -/
noncomputable def regularizedZeta (s : ℂ) : ℂ :=
  Function.update
    (fun z : ℂ => riemannZeta z - 1 / (z - 1))
    1
    (Real.eulerMascheroniConstant : ℂ)
    s

@[simp] theorem regularizedZeta_one :
    regularizedZeta 1 = (Real.eulerMascheroniConstant : ℂ) := by
  simp [regularizedZeta]

theorem regularizedZeta_eq
    {s : ℂ} (hs : s ≠ 1) :
    regularizedZeta s = riemannZeta s - 1 / (s - 1) := by
  simp [regularizedZeta, hs]

/-- The regularized zeta function is continuous at the removed pole. -/
theorem regularizedZeta_continuousAt_one :
    ContinuousAt regularizedZeta 1 := by
  unfold regularizedZeta
  rw [continuousAt_update_same]
  exact tendsto_riemannZeta_sub_one_div

/-- The regularized zeta function is analytic at s=1 by removability. -/
theorem regularizedZeta_analyticAt_one :
    AnalyticAt ℂ regularizedZeta 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [mem_compl_singleton_iff] at hs
    apply DifferentiableAt.congr_of_eventuallyEq
    · exact (differentiableAt_riemannZeta hs).sub
        ((differentiableAt_const (1 : ℂ)).div
          (differentiableAt_id.sub_const _)
          (sub_ne_zero.mpr hs))
    · filter_upwards [eventually_ne_nhds hs] with t ht
      simp [regularizedZeta, ht]
  · exact regularizedZeta_continuousAt_one

/-- Away from 1 the regularized expression is holomorphic by ordinary zeta analyticity. -/
theorem regularizedZeta_analyticAt
    {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ regularizedZeta s := by
  let U : Set ℂ := {1}ᶜ
  apply DifferentiableOn.analyticAt (s := U)
  · intro z hz
    have hz1 : z ≠ 1 := by
      simpa [U] using hz
    have hbase :
        DifferentiableAt ℂ
          (fun w : ℂ => riemannZeta w - 1 / (w - 1)) z := by
      exact (differentiableAt_riemannZeta hz1).sub
        ((differentiableAt_const (1 : ℂ)).div
          (differentiableAt_id.sub_const _)
          (sub_ne_zero.mpr hz1))
    have hreg : DifferentiableAt ℂ regularizedZeta z := by
      apply hbase.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz1] with t ht
      simp [regularizedZeta, ht]
    exact hreg.differentiableWithinAt
  · exact isOpen_compl_singleton.mem_nhds hs

/-- The pole-removed zeta is analytic everywhere. -/
theorem regularizedZeta_analytic :
    ∀ s : ℂ, AnalyticAt ℂ regularizedZeta s := by
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · exact regularizedZeta_analyticAt_one
  · exact regularizedZeta_analyticAt hs

/-- Pole-free continuation of the right-tail formula. -/
noncomputable def continuedFractionalTail (s : ℂ) : ℂ :=
  (1 - regularizedZeta s) / s

/-- On the positive half-plane the continued expression is analytic. -/
theorem continuedFractionalTail_analyticAt
    {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ continuedFractionalTail s := by
  unfold continuedFractionalTail
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  exact AnalyticAt.div
    (analyticAt_const.sub (regularizedZeta_analytic s))
    analyticAt_id
    hs0

/-- Away from s=1 this is exactly the familiar zeta expression. -/
theorem continuedFractionalTail_eq_zeta
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    continuedFractionalTail s =
      1 / (s - 1) - riemannZeta s / s := by
  rw [continuedFractionalTail, regularizedZeta_eq hs1]
  field_simp [hs0, hs1]
  ring


end MCore.RH.R0


namespace MCore.RH.R0

open Complex Set Filter Topology

/-- The complex fractional tail as a function of the Mellin parameter. -/
noncomputable def fractionalTailComplex (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1,
    ((t : ℂ) ^ (-s - 1)) * ((Int.fract t : ℝ) : ℂ)

/-- Positive real half-plane, the natural holomorphy domain of the tail integral. -/
def positiveHalfPlane : Set ℂ := {s : ℂ | 0 < s.re}

/-- The only analytic producer still needed for D1.2. -/
def TailMellinAnalytic : Prop :=
  ∀ s : ℂ, s ∈ positiveHalfPlane →
    AnalyticAt ℂ fractionalTailComplex s

/-- The pole-free zeta continuation is analytic throughout the positive half-plane. -/
theorem continuedFractionalTail_analyticOn :
    AnalyticOnNhd ℂ continuedFractionalTail positiveHalfPlane := by
  intro s hs
  exact continuedFractionalTail_analyticAt hs

/-- The fractional tail is analytic on the positive half-plane once its local Mellin producer exists. -/
theorem fractionalTailComplex_analyticOn
    (h : TailMellinAnalytic) :
    AnalyticOnNhd ℂ fractionalTailComplex positiveHalfPlane := by
  intro s hs
  exact h s hs

/-- The two analytic functions agree near s=2 by the Re(s)>1 Abel formula. -/
theorem fractionalTail_eventuallyEq_continued :
    fractionalTailComplex =ᶠ[𝓝 (2 : ℂ)] continuedFractionalTail := by
  have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [hmem] with s hs
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hs1 : s ≠ 1 := by
    intro h; subst s; norm_num at hs
  rw [continuedFractionalTail_eq_zeta hs0 hs1]
  exact tailFormulaRight_realized s hs

/-- Identity theorem on the convex positive half-plane. -/
theorem fractionalTail_eq_continued
    (h : TailMellinAnalytic) :
    EqOn fractionalTailComplex continuedFractionalTail positiveHalfPlane := by
  have hF := fractionalTailComplex_analyticOn h
  have hG := continuedFractionalTail_analyticOn
  have hpre : IsPreconnected positiveHalfPlane := by
    exact (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ positiveHalfPlane := by
    norm_num [positiveHalfPlane]
  exact hF.eqOn_of_preconnected_of_eventuallyEq
    hG hpre h2 fractionalTail_eventuallyEq_continued

/-- D1.2: analytic continuation of the Euler tail formula to Re(s)>0 away from s=1. -/
theorem tailAnalyticContinuation_of_mellin
    (h : TailMellinAnalytic) :
    ∀ s : ℂ, 0 < s.re → s ≠ 1 →
      fractionalTailComplex s =
        1 / (s - 1) - riemannZeta s / s := by
  intro s hs hs1
  have heq := fractionalTail_eq_continued h (show s ∈ positiveHalfPlane by exact hs)
  rw [heq]
  exact continuedFractionalTail_eq_zeta (ne_zero_of_re_pos hs) hs1


end MCore.RH.R0


namespace MCore.RH.R0

open Complex Set Filter Topology MeasureTheory Asymptotics

/-- Fractional-part tail kernel, cut off below 1. -/
noncomputable def fractionalTailKernel (t : ℝ) : ℂ :=
  Set.indicator (Ioi 1) (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) t

theorem fractionalTailKernel_aestronglyMeasurable :
    AEStronglyMeasurable fractionalTailKernel := by
  exact ((measurable_id.fract : Measurable (fun x : ℝ => Int.fract x)).complex_ofReal.indicator measurableSet_Ioi).aestronglyMeasurable

theorem fractionalTailKernel_norm_le_one (t : ℝ) :
    ‖fractionalTailKernel t‖ ≤ 1 := by
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [fractionalTailKernel, Set.indicator_of_mem ht]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · rw [fractionalTailKernel, Set.indicator_of_notMem ht, norm_zero]
    norm_num

/-- The cutoff fractional-part kernel is locally integrable on (0,∞). -/
theorem fractionalTailKernel_locallyIntegrable :
    LocallyIntegrableOn fractionalTailKernel (Ioi 0) := by
  refine (locallyIntegrableOn_const (s := Ioi (0 : ℝ)) (1 : ℂ)).mono_enorm
    fractionalTailKernel_aestronglyMeasurable ?_
  filter_upwards with t
  rw [enorm_le_iff_norm_le]
  simpa using fractionalTailKernel_norm_le_one t

/-- At infinity the cutoff fractional-part kernel is O(1). -/
theorem fractionalTailKernel_isBigO_atTop :
    fractionalTailKernel =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Eventually.of_forall ?_⟩
  intro t
  simpa using fractionalTailKernel_norm_le_one t

/-- Near 0 from the right the cutoff kernel is identically zero. -/
theorem fractionalTailKernel_eventually_zero_nhdsGT :
    fractionalTailKernel =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
  have hI : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    rw [mem_nhdsGT_iff_exists_Ioc_subset]
    exact ⟨1, by simp, subset_rfl⟩
  filter_upwards [hI] with t ht
  have ht' : t ∉ Ioi (1 : ℝ) := not_lt.mpr ht.2
  simp [fractionalTailKernel, Set.indicator_of_notMem ht']

/-- Hence the cutoff kernel satisfies any polynomial bound near 0; exponent 0 is enough here. -/
theorem fractionalTailKernel_isBigO_nhdsGT :
    fractionalTailKernel =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (0 : ℝ)) := by
  exact fractionalTailKernel_eventually_zero_nhdsGT.trans_isBigO
    (Asymptotics.isBigO_zero _ _)

/-- The set-integral tail is exactly the Mellin transform of the cutoff kernel at -s. -/
theorem fractionalTailComplex_eq_mellin (s : ℂ) :
    fractionalTailComplex s = mellin fractionalTailKernel (-s) := by
  unfold fractionalTailComplex mellin fractionalTailKernel
  simp_rw [← indicator_smul]
  rw [setIntegral_indicator measurableSet_Ioi]
  rw [inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  rfl

/-- The Mellin transform of the cutoff fractional-part kernel is holomorphic for Re(z)<0. -/
theorem fractionalTailKernel_mellin_differentiableAt
    {z : ℂ} (hz : z.re < 0) :
    DifferentiableAt ℂ (mellin fractionalTailKernel) z := by
  let b : ℝ := z.re - 1
  exact mellin_differentiableAt_of_isBigO_rpow
    fractionalTailKernel_locallyIntegrable
    (a := (0 : ℝ)) (b := b)
    (by simpa only [neg_zero, Real.rpow_zero] using fractionalTailKernel_isBigO_atTop)
    hz
    (by
      exact fractionalTailKernel_eventually_zero_nhdsGT.trans_isBigO
        (Asymptotics.isBigO_zero _ _))
    (by
      dsimp [b]
      linarith)

/-- Pointwise differentiability of the fractional tail on Re(s)>0. -/
theorem fractionalTailComplex_differentiableAt
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ fractionalTailComplex s := by
  have hneg : (-s).re < 0 := by
    simpa only [neg_re, neg_lt_zero] using hs
  have hdiff :
      DifferentiableAt ℂ (fun z : ℂ => mellin fractionalTailKernel (-z)) s := by
    exact (fractionalTailKernel_mellin_differentiableAt hneg).comp s
      differentiableAt_id.neg
  apply hdiff.congr_of_eventuallyEq
  exact Eventually.of_forall (fun z => fractionalTailComplex_eq_mellin z)

/-- Material producer for D1.2: the fractional tail is analytic throughout Re(s)>0. -/
theorem tailMellinAnalytic_realized : TailMellinAnalytic := by
  intro s hs
  have hspos : 0 < s.re := by
    simpa [positiveHalfPlane] using hs
  apply DifferentiableOn.analyticAt (s := positiveHalfPlane)
  · intro z hz
    have hzpos : 0 < z.re := by
      simpa [positiveHalfPlane] using hz
    exact (fractionalTailComplex_differentiableAt hzpos).differentiableWithinAt
  · exact (isOpen_lt continuous_const continuous_re).mem_nhds hspos

/-- D1.2 is fully realized from the concrete Mellin producer. -/
theorem tailAnalyticContinuation_realized :
    ∀ s : ℂ, 0 < s.re → s ≠ 1 →
      fractionalTailComplex s =
        1 / (s - 1) - riemannZeta s / s := by
  exact tailAnalyticContinuation_of_mellin tailMellinAnalytic_realized


end MCore.RH.R0


namespace MCore.RH.R0

open MeasureTheory Set Complex

/-- The fractional Mellin integrand is integrable on the tail for Re(s)>0. -/
theorem fractional_mellin_tail_integrable
    (s : ℂ) (hs0 : 0 < s.re) :
    IntegrableOn
      (fun t : ℝ => ((t : ℂ) ^ (-s - 1)) * ((Int.fract t : ℝ) : ℂ))
      (Ioi 1) := by
  have hpow :
      IntegrableOn
        (fun t : ℝ => (t : ℂ) ^ (-s - 1))
        (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt
      (by simp only [sub_re, neg_re, one_re]; linarith)
      zero_lt_one
  apply Integrable.mono' hpow.norm
  · exact AEStronglyMeasurable.mul
      hpow.aestronglyMeasurable
      ((measurable_id.fract : Measurable (fun x : ℝ => Int.fract x)).complex_ofReal.aestronglyMeasurable.restrict)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [norm_mul]
    have hfract : ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le
    calc
      ‖(t : ℂ) ^ (-s - 1)‖ * ‖((Int.fract t : ℝ) : ℂ)‖
          ≤ ‖(t : ℂ) ^ (-s - 1)‖ * 1 :=
        mul_le_mul_of_nonneg_left hfract (norm_nonneg _)
      _ = ‖(t : ℂ) ^ (-s - 1)‖ := by ring

/-- The near-zero fractional Mellin integrand is integrable for Re(s)<1. -/
theorem fractional_mellin_nearZero_integrable
    (s : ℂ) (hs1 : s.re < 1) :
    IntegrableOn
      (fun t : ℝ => ((t : ℂ) ^ (-s - 1)) * ((Int.fract t : ℝ) : ℂ))
      (Ioc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  rw [intervalIntegrable_congr_uIoo
    (g := fun t : ℝ => (t : ℂ) ^ (-s)) ?_]
  · exact intervalIntegral.intervalIntegrable_cpow'
      (by simp only [neg_re]; linarith)
  · intro t ht
    rw [uIoo_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    dsimp only
    rw [Int.fract_eq_self.2 ⟨ht0.le, ht1⟩]
    calc
      _ = (t : ℂ) ^ (-s - 1) * (t : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
      _ = _ := by rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht0.ne')]; congr 1; ring

/-- Split the Mellin transform of fract at t=1. -/
theorem mellin_fract_split
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin fractRepresentativeC (-s) =
      (∫ t : ℝ in Ioo 0 1,
        ((t : ℂ) ^ (-s - 1)) * ((Int.fract t : ℝ) : ℂ)) +
      fractionalTailComplex s := by
  rw [mellin]
  simp only [fractRepresentativeC, smul_eq_mul]
  have hnear := fractional_mellin_nearZero_integrable s hs1
  have htail := fractional_mellin_tail_integrable s hs0
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hnear htail]
  rw [integral_Ioc_eq_integral_Ioo]
  rfl

/-- The exact fractional-zeta Mellin identity is now material on the critical strip. -/
theorem fractionalZetaMellinIdentity_realized :
    FractionalZetaMellinIdentity := by
  intro s hs0 hs1
  have hsne1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs1
  rw [mellin_fract_split s hs0 hs1]
  rw [d1_nearZero_identity s hs1]
  rw [tailAnalyticContinuation_realized s hs0 hsne1]
  have hsne0 : s ≠ 0 := ne_zero_of_re_pos hs0
  field_simp [hsne0, hsne1]
  ring

/-- D1 is closed all the way to the Mellin transform of rho_0. -/
theorem mellin_rho_base_realized
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (rhoRepresentativeC 0) s = - riemannZeta s / s := by
  exact mellin_rho_base_of_fractionalZeta
    fractionalZetaMellinIdentity_realized s hs0 hs1

/-- D1 for the full concrete generator family. -/
theorem mellin_rho_realized
    (n : ℕ) (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (rhoRepresentativeC n) s =
      - (((rhoIndex n : ℕ) : ℂ) ^ (-s)) * riemannZeta s / s := by
  rw [mellin_rhoRepresentativeC_dilate]
  rw [mellin_rho_base_realized s hs0 hs1]
  ring


end MCore.RH.R0

#print axioms MCore.RH.R0.fractionalZetaMellinIdentity_realized
#print axioms MCore.RH.R0.mellin_rho_realized

