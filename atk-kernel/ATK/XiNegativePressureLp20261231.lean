import ATK.XiOrientedMultiplicity20261231
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Horizontal negative pressure, exact Lp threshold sufficient for RH
Use actual interval integrability, not the Bochner integral's convention of
returning zero on nonintegrable functions. Off-axis zero-free intervals are
kept as a universal obligation; no numeric or spectral premise assumed.
-/
open Complex Filter Topology Set Metric MeasureTheory
open scoped Real
namespace ATK.XiOrientedMultiplicity
open ATK.ClosedMath.Jensen (xiE xiE_zero_iff)
open ATK.XiAnalitica (analyticAt_xiE rh_iff_xiE_direita)

noncomputable def horizontalPressure (t σ : ℝ) : ℝ :=
  negativePressure xiE ((σ:ℂ)+(t:ℂ)*I)

theorem horizontalPressure_nonneg (t σ : ℝ) : 0≤horizontalPressure t σ := by
  unfold horizontalPressure negativePressure
  exact le_max_right _ _

/-- An actual external zero obstructs every fixed p≥1 on an explicit
nontrivial horizontal subinterval contained in the right critical strip.
Its left endpoint is chosen from the proved local radius and distances,
not from an assumed zero-free domain. -/
theorem external_zero_nonintegrable_lp {p : ℝ} (hp : 1≤p) {z : ℂ}
    (hβ : 1/2<z.re) (hβ1 : z.re<1) (hz : xiE z=0) :
    ∃ a : ℝ, 1/2<a ∧ a<z.re ∧
      ¬ IntervalIntegrable (fun σ => horizontalPressure z.im σ ^ p) volume a z.re := by
  obtain ⟨m,hm,_,_,hregular⟩ := xi_oriented_detector z
  have hmpos : 0 < m := by
    by_contra hn
    have h0 : m=0 := by omega
    exact (hregular.mp h0) hz
  have hmR : (0:ℝ) < m := by exact_mod_cast hmpos
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (negativePressure_local_lower hm hmpos))
  let r : ℝ := min (min δ (z.re-1/2)) ((m:ℝ)/2) / 2
  have hβpos : 0 < z.re-1/2 := by linarith
  have hr : 0<r := by dsimp [r]; positivity
  have hrd : r<δ := by
    have hn : min (min δ (z.re-1/2)) ((m:ℝ)/2) ≤ δ :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp [r]; linarith
  have hrβ : r<z.re-1/2 := by
    have hn : min (min δ (z.re-1/2)) ((m:ℝ)/2) ≤ z.re-1/2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp [r]; linarith
  have hrm : r≤(m:ℝ)/2 := by
    have hn := min_le_right (min δ (z.re-1/2)) ((m:ℝ)/2)
    dsimp [r]; linarith
  let a : ℝ := z.re-r
  have ha : 1/2<a := by dsimp [a]; linarith
  have hab : a<z.re := by dsimp [a]; linarith
  refine ⟨a,ha,hab,?_⟩
  intro hint
  have hi : IntegrableOn (fun σ => horizontalPressure z.im σ ^ p) (Ioo a z.re) := by
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le
      (by finiteness) (by finiteness)).mp hint
  have hi' : Integrable (fun σ => 2/(m:ℝ) * horizontalPressure z.im σ ^ p)
      (volume.restrict (Ioo a z.re)) := hi.const_mul _
  have hInv : IntegrableOn (fun σ => (σ-z.re)⁻¹) (Ioo a z.re) := by
    refine hi'.mono' ((measurable_id.sub_const z.re).inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    let e : ℝ := z.re-σ
    have he : 0<e := by dsimp [e]; linarith [hσ.2]
    have her : e<r := by dsimp [e]; have := hσ.1; dsimp [a] at this; linarith
    have hed : dist e (0:ℝ)<δ := by rw [Real.dist_eq,sub_zero,abs_of_pos he]; exact her.trans hrd
    have hepos : e ∈ Ioi (0:ℝ) := he
    have hL := hnear hed hepos
    have hzsub : z-(e:ℂ) = (σ:ℂ)+(z.im:ℂ)*I := by
      apply Complex.ext <;> simp [e,Complex.mul_re,Complex.mul_im]
    rw [hzsub] at hL
    change (m:ℝ)/(2*e) ≤ horizontalPressure z.im σ at hL
    have h1 : 1≤horizontalPressure z.im σ := by
      refine le_trans ?_ hL
      apply (le_div_iff₀ (by positivity : 0<2*e)).2
      linarith
    have hpow : horizontalPressure z.im σ ≤ horizontalPressure z.im σ ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hp
    rw [Real.norm_eq_abs,abs_inv,abs_of_neg (sub_neg.mpr hσ.2),neg_sub]
    change e⁻¹ ≤ _
    calc
      e⁻¹ = (2/(m:ℝ))*((m:ℝ)/(2*e)) := by field_simp [he.ne',hmR.ne'] <;> ring
      _ ≤ (2/(m:ℝ))*horizontalPressure z.im σ :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hintInv : IntervalIntegrable (fun σ => (σ-z.re)⁻¹) volume a z.re :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le
      (by finiteness) (by finiteness)).mpr hInv
  rcases intervalIntegrable_sub_inv_iff.mp hintInv with h | h
  · exact hab.ne h
  · apply h
    rw [uIcc_of_le hab.le]
    exact ⟨hab.le,le_rfl⟩

/-- p≥1: exact horizontal integrability criterion; the universal independent
integrability statement remains the mathematical obligation. -/
theorem rh_iff_horizontal_pressure_lp {p : ℝ} (hp : 1≤p) :
    RiemannHypothesis ↔ ∀ t a b : ℝ, 1/2<a → a≤b → b<1 →
      IntervalIntegrable (fun σ => horizontalPressure t σ ^ p) volume a b := by
  constructor
  · intro h t a b ha hab hb
    have hC : ContinuousOn (fun σ => horizontalPressure t σ ^ p) (uIcc a b) := by
      rw [uIcc_of_le hab]
      intro σ hσ
      have hs : 1/2<((σ:ℂ)+(t:ℂ)*I).re := by
        simp [Complex.mul_re]
        linarith [ha,hσ.1]
      have hz := rh_iff_xiE_direita.mp h _ hs
      have hL := continuous_logDeriv_re (analyticAt_xiE _) hz
      have hN : ContinuousAt (fun w => negativePressure xiE w) ((σ:ℂ)+(t:ℂ)*I) := by
        unfold negativePressure
        exact hL.neg.max continuousAt_const
      have hline : Continuous fun s : ℝ => (s:ℂ)+(t:ℂ)*I := by fun_prop
      have hcomp : ContinuousAt (horizontalPressure t) σ := by
        unfold horizontalPressure
        exact hN.comp (f := fun s : ℝ => (s:ℂ)+(t:ℂ)*I) (x:=σ) hline.continuousAt
      exact (hcomp.rpow_const (Or.inr (by linarith : 0≤p))).continuousWithinAt
    exact hC.intervalIntegrable
  · intro huv
    apply rh_iff_xiE_direita.mpr
    intro z hβ hz
    have hβ1 := (xiE_zero_iff z).mp hz |>.2.2
    obtain ⟨a,ha,hab,hbad⟩ := external_zero_nonintegrable_lp hp hβ hβ1 hz
    exact hbad (huv z.im a z.re ha hab.le hβ1)

#print axioms horizontalPressure_nonneg
#print axioms external_zero_nonintegrable_lp
#print axioms rh_iff_horizontal_pressure_lp
end ATK.XiOrientedMultiplicity
