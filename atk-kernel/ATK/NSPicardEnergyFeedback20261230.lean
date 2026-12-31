
import ATK.NSIntrinsicPicardEnvelopes20261230
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry
namespace ATK.NSSpectralEnergyWindow

/-- The old lower profile itself supplies a positive enstrophy budget. -/
noncomputable def picardLowerEnstrophy (D : Dado) (τ : ℝ) : ℝ :=
  ∫ ξ, ‖ξ‖^2*(picardLowerProfile D τ ξ)^2

theorem picardLowerEnstrophy_nonneg (D : Dado) (τ : ℝ) :
    0≤picardLowerEnstrophy D τ := integral_nonneg fun _ => by positivity

theorem picardLowerEnstrophy_le {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) :
    picardLowerEnstrophy D τ ≤ Q 1 (fun ξ => v (ξ,q)) := by
  have hqT : q∈Icc 0 T := ⟨hq.1,hq.2.trans hτ.2⟩
  have hL := integrable_weighted_profile (picardLowerProfile_measurable D τ) (Rad_pos D.M₀).le
    (show (2:ℕ)≤3 by decide) (fun ξ => (picard_profiles_intrinsic_bounds D hτ.1 ξ).2.2)
  have hE := integrable_Q (m:=4) (k:=1) (by decide) (hF.cont_slice hqT) (hR q)
  unfold picardLowerEnstrophy Q
  apply integral_mono hL hE
  intro ξ
  simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (picard_profiles_intrinsic_bounds D hτ.1 ξ).2.2.1
    (picard_profiles_control_solution hv hF hR hτ hq ξ).1 2) (show 0≤‖ξ‖^2 by positivity)

/-- The dissipated energy is no longer bounded by the initial energy
alone: the certified lower enstrophy supplies a nonnegative linear loss. -/
theorem picard_energy_feedback {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) :
    Q 0 (fun ξ => v (ξ,q)) + 2*D.c*picardLowerEnstrophy D τ*q ≤ Q 0 D.v₀ := by
  let B := picardLowerEnstrophy D τ
  let F := fun s => Q 0 (fun ξ => v (ξ,s)) + 2*D.c*B*s
  let F' := fun s => -(2*D.c)*Q 1 (fun ξ => v (ξ,s))+2*D.c*B
  have hsub : Icc (0:ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have hder : ∀ s∈Icc 0 τ, HasDerivWithinAt F (F' s) (Icc 0 τ) s := by
    intro s hs
    have h1 := energy_derivative_exact hF (hsub hs)
    have h2 : HasDerivWithinAt (fun x : ℝ => 2*D.c*B*x) (2*D.c*B) (Icc 0 T) s := by
      simpa using ((hasDerivAt_id s).const_mul (2*D.c*B)).hasDerivWithinAt
    exact (h1.add h2).mono hsub
  have hn : ∀ s∈Icc 0 τ, F' s≤0 := by
    intro s hs
    have h := mul_le_mul_of_nonneg_left (picardLowerEnstrophy_le hv hF hR hτ hs)
      (show 0≤2*D.c by positivity [D.hc])
    dsimp [F',B]
    linarith only [h]
  have ha : AntitoneOn F (Icc 0 τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) τ)
      (f':=F') (fun s hs => (hder s hs).continuousWithinAt) ?_ ?_
    · intro s hs
      exact (hder s (interior_subset hs)).mono interior_subset
    · intro s hs
      exact hn s (interior_subset hs)
  have h := ha ⟨le_rfl,hτ.1⟩ hq hq.1
  have hinit : (fun ξ => v (ξ,0))=D.v₀ := funext fun ξ => sol_zero (hτ.1.trans hτ.2) hv ξ
  dsimp [F,B] at h
  rw [hinit] at h
  simpa using h

/-- A positive quadratic feedback budget computed from initial data. -/
noncomputable def picardFeedbackBudget (D : Dado) (τ q : ℝ) : ℝ :=
  Q 0 D.v₀*q - D.c*picardLowerEnstrophy D τ*q^2

theorem picardFeedbackBudget_mono {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) :
    0≤picardFeedbackBudget D τ q ∧
    picardFeedbackBudget D τ q≤picardFeedbackBudget D τ τ ∧
    picardFeedbackBudget D τ τ≤Q 0 D.v₀*τ := by
  let B := picardLowerEnstrophy D τ
  let A := Q 0 D.v₀
  have hB : 0≤B := picardLowerEnstrophy_nonneg D τ
  have hC : 0≤D.c*B := mul_nonneg D.hc.le hB
  have hE := picard_energy_feedback hv hF hR hτ (show τ∈Icc 0 τ from ⟨hτ.1,le_rfl⟩)
  have hAt : 2*D.c*B*τ≤A := by
    change Q 0 (fun ξ => v (ξ,τ))+2*D.c*B*τ≤A at hE
    linarith only [hE,Q_nonneg 0 (fun ξ => v (ξ,τ))]
  have hAq : D.c*B*q≤A := by
    have hp := mul_le_mul_of_nonneg_left hq.2 hC
    have hnon := mul_nonneg hC hτ.1
    linarith only [hAt,hp,hnon]
  have hsum : D.c*B*(τ+q)≤A := by
    have hp := mul_le_mul_of_nonneg_left hq.2 hC
    linarith only [hAt,hp]
  constructor
  · unfold picardFeedbackBudget
    change 0≤A*q-D.c*B*q^2
    have hm := mul_nonneg (sub_nonneg.mpr hAq) hq.1
    nlinarith only [hm]
  constructor
  · unfold picardFeedbackBudget
    change A*q-D.c*B*q^2≤A*τ-D.c*B*τ^2
    have hm := mul_nonneg (sub_nonneg.mpr hsum) (sub_nonneg.mpr hq.2)
    nlinarith only [hm]
  · unfold picardFeedbackBudget
    exact sub_le_self _ (by positivity [D.hc,picardLowerEnstrophy_nonneg D τ])

/-- The full nonlinear Duhamel vector is bounded by the feedback integral,
with the exact quadratic correction and no guessed scalar cancellation. -/
theorem duhamel_feedback_bound {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) (ξ : E3) :
    ‖Iduh D.c (Gv v) ξ q‖ ≤ 2*π*‖ξ‖*picardFeedbackBudget D τ q := by
  have hqT : q∈Icc 0 T := ⟨hq.1,hq.2.trans hτ.2⟩
  let B := picardLowerEnstrophy D τ
  let A := Q 0 D.v₀
  have hsub : Icc (0:ℝ) q ⊆ Icc 0 T := Icc_subset_Icc_right hqT.2
  have hI : IntervalIntegrable (fun s => Q 0 (fun ξ => v (ξ,s))) volume 0 q :=
    ((continuousOn_Q hF 0).mono (by rw [uIcc_of_le hq.1]; exact hsub)).intervalIntegrable
  have hJ : IntervalIntegrable (fun s => A-2*D.c*B*s) volume 0 q :=
    (by fun_prop : Continuous (fun s => A-2*D.c*B*s)).intervalIntegrable _ _
  have hbudget : (∫ s in (0:ℝ)..q, Q 0 (fun ξ => v (ξ,s))) ≤ picardFeedbackBudget D τ q := by
    calc
      _ ≤ ∫ s in (0:ℝ)..q, A-2*D.c*B*s := by
        refine intervalIntegral.integral_mono_on hq.1 hI hJ fun s hs => ?_
        have h := picard_energy_feedback hv hF hR hτ ⟨hs.1,hs.2.trans hq.2⟩
        linarith only [h]
      _ = _ := by
        have hj : IntervalIntegrable (fun s : ℝ => 2*D.c*B*s) volume 0 q := (by fun_prop : Continuous (fun s : ℝ => 2*D.c*B*s)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub intervalIntegrable_const hj,intervalIntegral.integral_const_mul,
          integral_id,intervalIntegral.integral_const]
        unfold picardFeedbackBudget A B
        ring
  exact (duhamel_energy_bound hv hF ξ hqT).trans
    (mul_le_mul_of_nonneg_left hbudget (by positivity))

theorem feedback_budget_strict {D : Dado} {τ : ℝ}
    (hτ : 0<τ) (hB : 0<picardLowerEnstrophy D τ) :
    picardFeedbackBudget D τ τ < Q 0 D.v₀*τ := by
  unfold picardFeedbackBudget
  exact sub_lt_self _ (by positivity [D.hc])

#print axioms picardLowerEnstrophy_nonneg
#print axioms picardLowerEnstrophy_le
#print axioms picard_energy_feedback
#print axioms picardFeedbackBudget_mono
#print axioms duhamel_feedback_bound
#print axioms feedback_budget_strict

/-- Second envelope iteration, preserving the old bound and subtracting
the energy already proved dissipated by the old lower profile. -/
noncomputable def picardFeedbackUpper (D : Dado) (τ : ℝ) (ξ : E3) : ℝ :=
  min (picardUpperProfile D τ ξ)
    (max 0 (‖D.v₀ ξ‖+2*π*‖ξ‖*picardFeedbackBudget D τ τ))

noncomputable def picardFeedbackLower (D : Dado) (τ : ℝ) (ξ : E3) : ℝ :=
  max (picardLowerProfile D τ ξ)
    (max 0 (hk D.c ξ τ*‖D.v₀ ξ‖-2*π*‖ξ‖*picardFeedbackBudget D τ τ))

theorem feedback_profiles_measurable (D : Dado) (τ : ℝ) :
    Measurable (picardFeedbackUpper D τ) ∧ Measurable (picardFeedbackLower D τ) := by
  have hh : Continuous (fun ξ : E3 => hk D.c ξ τ) := by unfold hk; fun_prop
  constructor
  · unfold picardFeedbackUpper
    exact (picardUpperProfile_measurable D τ).min (measurable_const.max
      (D.cont.norm.measurable.add ((continuous_norm.measurable.const_mul (2*π)).mul_const _)))
  · unfold picardFeedbackLower
    exact (picardLowerProfile_measurable D τ).max (measurable_const.max
      ((hh.measurable.mul D.cont.norm.measurable).sub ((continuous_norm.measurable.const_mul (2*π)).mul_const _)))

theorem feedback_profiles_intrinsic_bounds (D : Dado) {τ : ℝ} (hτ : 0≤τ)
    (hb : 0≤picardFeedbackBudget D τ τ) (ξ : E3) :
    0≤picardFeedbackUpper D τ ξ ∧ picardFeedbackUpper D τ ξ≤picardUpperProfile D τ ξ ∧
    picardLowerProfile D τ ξ≤picardFeedbackLower D τ ξ ∧
    picardFeedbackLower D τ ξ≤Rad D.M₀*((1+‖ξ‖)^4)⁻¹ := by
  have h := picard_profiles_intrinsic_bounds D hτ ξ
  unfold picardFeedbackUpper picardFeedbackLower
  refine ⟨le_min h.1 (le_max_left _ _),min_le_left _ _,le_max_left _ _,max_le h.2.2.2 ?_⟩
  apply max_le (by positivity [Rad_pos D.M₀])
  have h1 := mul_le_mul_of_nonneg_right (hk_le_one D.hc.le hτ ξ) (norm_nonneg (D.v₀ ξ))
  have hD : D.M₀≤Rad D.M₀ := by unfold Rad; linarith [le_max_left D.M₀ 0,le_max_right D.M₀ 0]
  have h2 := (D.cota.le_inv ξ).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  have h3 : 0≤2*π*‖ξ‖*picardFeedbackBudget D τ τ := by positivity
  linarith only [h1,h2,h3]

/-- For every actual slice within the same Picard interval, the old
envelopes remain valid and the smaller residual budget improves them. -/
theorem feedback_profiles_control_solution {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) (ξ : E3) :
    picardFeedbackLower D τ ξ ≤ ‖v (ξ,q)‖ ∧ ‖v (ξ,q)‖ ≤ picardFeedbackUpper D τ ξ := by
  have hqT : q∈Icc 0 T := ⟨hq.1,hq.2.trans hτ.2⟩
  have hprev := picard_profiles_control_solution hv hF hR hτ hq ξ
  have hD := hv.duhamel (ξ,q)
  rw [duh,clamp_of_mem hqT] at hD
  have hres := (duhamel_feedback_bound hv hF hR hτ hq ξ).trans
    (mul_le_mul_of_nonneg_left (picardFeedbackBudget_mono hv hF hR hτ hq).2.1 (by positivity))
  have hhk : hk D.c ξ τ ≤ hk D.c ξ q := by
    unfold hk
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hq.2 (show 0≤D.c*‖ξ‖^2 by positivity [D.hc])
    linarith
  have hhk' := mul_le_mul_of_nonneg_right hhk (norm_nonneg (D.v₀ ξ))
  have hheat := mul_le_mul_of_nonneg_right (hk_le_one D.hc.le hq.1 ξ) (norm_nonneg (D.v₀ ξ))
  have heq : v (ξ,q)-Iduh D.c (Gv v) ξ q = hk D.c ξ q • D.v₀ ξ := by
    conv_lhs => rw [hD]
    abel
  have hl := norm_sub_le (v (ξ,q)) (Iduh D.c (Gv v) ξ q)
  rw [heq,norm_smul,Real.norm_of_nonneg (hk_pos D.c ξ q).le] at hl
  have hu := norm_add_le (hk D.c ξ q • D.v₀ ξ) (Iduh D.c (Gv v) ξ q)
  rw [←hD,norm_smul,Real.norm_of_nonneg (hk_pos D.c ξ q).le] at hu
  constructor
  · unfold picardFeedbackLower
    exact max_le hprev.1 (max_le (norm_nonneg _) (by linarith only [hres,hhk',hl]))
  · unfold picardFeedbackUpper
    exact le_min hprev.2 ((show ‖v (ξ,q)‖≤‖D.v₀ ξ‖+2*π*‖ξ‖*picardFeedbackBudget D τ τ by
      linarith only [hres,hheat,hu]).trans (le_max_right _ _))

/-- Positive spectral floor grows strictly at every nonzero frequency if
a positive amount of enstrophy was captured by the first envelope. -/
theorem feedback_lower_strict_at (D : Dado) {τ : ℝ} (hτ : 0<τ)
    (hB : 0<picardLowerEnstrophy D τ) {ξ : E3} (hξ : ξ≠0)
    (hfloor : 0≤spectralFloor D τ ξ) :
    picardLowerProfile D τ ξ < picardFeedbackLower D τ ξ := by
  have hbud := feedback_budget_strict (D:=D) hτ hB
  have hm := mul_lt_mul_of_pos_left hbud (show 0<2*π*‖ξ‖ by positivity [norm_pos_iff.mpr hξ])
  have hlt : spectralFloor D τ ξ <
      hk D.c ξ τ*‖D.v₀ ξ‖-2*π*‖ξ‖*picardFeedbackBudget D τ τ := by
    unfold spectralFloor
    nlinarith only [hm]
  change max 0 (spectralFloor D τ ξ) <
    max (picardLowerProfile D τ ξ) (max 0 (hk D.c ξ τ*‖D.v₀ ξ‖-2*π*‖ξ‖*picardFeedbackBudget D τ τ))
  rw [max_eq_right hfloor]
  exact hlt.trans_le ((le_max_right _ _).trans (le_max_right _ _))

noncomputable def picardFeedbackUpperE (D : Dado) (τ : ℝ) : ℝ :=
  ∫ ξ, ‖ξ‖^2*(picardFeedbackUpper D τ ξ)^2

noncomputable def picardFeedbackLowerY (D : Dado) (τ : ℝ) : ℝ :=
  ∫ ξ, ‖ξ‖^3*(picardFeedbackLower D τ ξ)^2

/-- Simultaneous rigorous improvement and actual solution comparison,
with all weighted integrals on the complete frequency space. -/
theorem feedback_integrated_envelopes {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) :
    picardLowerThirdMoment D τ ≤ picardFeedbackLowerY D τ ∧
    picardFeedbackLowerY D τ ≤ momentPower 3 (fun ξ => v (ξ,q)) ∧
    Q 1 (fun ξ => v (ξ,q)) ≤ picardFeedbackUpperE D τ ∧
    picardFeedbackUpperE D τ ≤ picardUpperEnstrophy D τ := by
  have hb := (picardFeedbackBudget_mono hv hF hR hτ (show τ∈Icc 0 τ from ⟨hτ.1,le_rfl⟩)).1
  have hR0 := (Rad_pos D.M₀).le
  have hqT : q∈Icc 0 T := ⟨hq.1,hq.2.trans hτ.2⟩
  have hL := integrable_weighted_profile (picardLowerProfile_measurable D τ) hR0
    (show (3:ℕ)≤3 by decide) (fun ξ => (picard_profiles_intrinsic_bounds D hτ.1 ξ).2.2)
  have hU := integrable_weighted_profile (picardUpperProfile_measurable D τ) hR0
    (show (2:ℕ)≤3 by decide) (fun ξ => ⟨(picard_profiles_intrinsic_bounds D hτ.1 ξ).1,
      (picard_profiles_intrinsic_bounds D hτ.1 ξ).2.1⟩)
  have hFL := integrable_weighted_profile (feedback_profiles_measurable D τ).2 hR0
    (show (3:ℕ)≤3 by decide) (fun ξ =>
      ⟨(picard_profiles_intrinsic_bounds D hτ.1 ξ).2.2.1.trans
          (feedback_profiles_intrinsic_bounds D hτ.1 hb ξ).2.2.1,
        (feedback_profiles_intrinsic_bounds D hτ.1 hb ξ).2.2.2⟩)
  have hFU := integrable_weighted_profile (feedback_profiles_measurable D τ).1 hR0
    (show (2:ℕ)≤3 by decide) (fun ξ =>
      ⟨(feedback_profiles_intrinsic_bounds D hτ.1 hb ξ).1,
       (feedback_profiles_intrinsic_bounds D hτ.1 hb ξ).2.1.trans
          (picard_profiles_intrinsic_bounds D hτ.1 ξ).2.1⟩)
  obtain ⟨C5,hC5⟩ := hF.pesos 5
  have hY := momentPower_integrable (hF.cont_slice hqT) 3 (hC5 q hqT)
  have hE := integrable_Q (m:=4) (k:=1) (by decide) (hF.cont_slice hqT) (hR q)
  refine ⟨?_,?_,?_,?_⟩
  · unfold picardLowerThirdMoment picardFeedbackLowerY
    exact integral_mono hL hFL (fun ξ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (picard_profiles_intrinsic_bounds D hτ.1 ξ).2.2.1
        (feedback_profiles_intrinsic_bounds D hτ.1 hb ξ).2.2.1 2) (by positivity))
  · unfold picardFeedbackLowerY momentPower
    exact integral_mono hFL hY (fun ξ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((picard_profiles_intrinsic_bounds D hτ.1 ξ).2.2.1.trans
        (feedback_profiles_intrinsic_bounds D hτ.1 hb ξ).2.2.1)
        (feedback_profiles_control_solution hv hF hR hτ hq ξ).1 2) (by positivity))
  · unfold Q picardFeedbackUpperE
    apply integral_mono hE hFU
    intro ξ
    simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (feedback_profiles_control_solution hv hF hR hτ hq ξ).2 2) (show 0≤‖ξ‖^2 by positivity)
  · unfold picardFeedbackUpperE picardUpperEnstrophy
    exact integral_mono hFU hU (fun ξ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (feedback_profiles_intrinsic_bounds D hτ.1 hb ξ).1
        (feedback_profiles_intrinsic_bounds D hτ.1 hb ξ).2.1 2) (by positivity))

/-- The improved initial-data feedback certificate consumes the original
global witness, with no externally supplied trajectory. -/
theorem global_of_intrinsic_picard_feedback (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {τ η : ℝ}
    (hτ : τ∈Ico 0 (T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀))
    (hη : 0<η) (hηc : η≤4*π^2*ν)
    (hA0 : 0<Q 0 (v0S S))
    (hmargin : 2*π^5*(picardFeedbackUpperE (dadoNS ν hν S) τ)^2 ≤
      (4*π^2*ν-η)^2*picardFeedbackLowerY (dadoNS ν hν S) τ)
    (hbudget : momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν) +
      2*η*((angularCap (4*π^2*ν))^3/(Q 0 (v0S S))^2)*τ) :
    modeloNS.GlobalSmooth (ν,(S:E3→E3)) := by
  let D := dadoNS ν hν S
  let T := T₀ D.c D.M₀
  have hT : 0<T := T₀_pos D.hc D.M₀
  obtain ⟨v,hv,hR,hd,hh⟩ := existe_local_sim D (ip_v0 S hdiv) (herm_v0 S)
  have hF := solF_of_sol hν hT hv hd hh
  refine global_of_uniform_spectral_budget_initial_energy ν hν S hdiv hT hv hd hh
    hτ hη hηc hA0 ?_ hbudget
  intro q hq
  obtain ⟨_,hY,hE,_⟩ := feedback_integrated_envelopes hv hF hR (Ico_subset_Icc_self hτ) hq
  have hE' := pow_le_pow_left₀ (Q_nonneg 1 (fun ξ => v (ξ,q))) hE 2
  have hmul := mul_le_mul_of_nonneg_left hE' (show 0≤2*π^5 by positivity)
  exact hmul.trans (hmargin.trans (mul_le_mul_of_nonneg_left hY (sq_nonneg _)))

#print axioms feedback_profiles_measurable
#print axioms feedback_profiles_intrinsic_bounds
#print axioms feedback_profiles_control_solution
#print axioms feedback_lower_strict_at
#print axioms feedback_integrated_envelopes
#print axioms global_of_intrinsic_picard_feedback


/-- The feedback is genuinely nonzero for sufficiently small positive
attained time whenever the initial enstrophy is positive. -/
theorem feedback_nonvacuous (D : Dado) (hE : 0<Q 1 D.v₀) :
    ∃ τ∈Ioo 0 (T₀ D.c D.M₀), 0<picardLowerEnstrophy D τ ∧
      picardFeedbackBudget D τ τ<Q 0 D.v₀*τ ∧
      ∃ ξ : E3, ξ≠0 ∧ picardLowerProfile D τ ξ<picardFeedbackLower D τ ξ := by
  have hl := tendsto_integrated_picard_profile (picardLowerProfile D) (Rad D.M₀)
    (show (2:ℕ)≤3 by decide) (picardLowerProfile_measurable D)
    (fun τ hτ ξ => (picard_profiles_intrinsic_bounds D hτ ξ).2.2)
    (fun ξ => by unfold picardLowerProfile spectralFloor hk; fun_prop)
  have htend : Tendsto (picardLowerEnstrophy D) (𝓝[≥] (0:ℝ)) (𝓝 (Q 1 D.v₀)) := by
    unfold picardLowerEnstrophy Q
    simpa only [(picard_profiles_initial D _).2] using hl
  have he : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0<picardLowerEnstrophy D τ :=
    (htend.eventually_const_lt hE).filter_mono (nhdsWithin_mono (0:ℝ) Ioi_subset_Ici_self)
  have hT := T₀_pos D.hc D.M₀
  have hτT : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ<T₀ D.c D.M₀ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (show ∀ᶠ τ in 𝓝 (0:ℝ),τ<T₀ D.c D.M₀ from isOpen_Iio.mem_nhds hT)
  have hτpos : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0<τ := self_mem_nhdsWithin
  letI : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨τ,hB,hτ,hτT⟩ := (he.and (hτpos.and hτT)).exists
  refine ⟨τ,⟨hτ,hτT⟩,hB,feedback_budget_strict hτ hB,?_⟩
  have hex : ∃ ξ : E3, ‖ξ‖^2*(picardLowerProfile D τ ξ)^2 ≠ 0 := by
    by_contra! hn
    have hz : picardLowerEnstrophy D τ=0 := by
      unfold picardLowerEnstrophy
      simp only [hn,integral_zero]
    linarith
  obtain ⟨ξ,hξ⟩ := hex
  have hξ0 : ξ≠0 := by intro hz; exact hξ (by simp [hz])
  have hfloor : 0≤spectralFloor D τ ξ := by
    by_contra! hn
    exact hξ (by simp [picardLowerProfile,max_eq_left hn.le])
  exact ⟨ξ,hξ0,feedback_lower_strict_at D hτ hB hξ0 hfloor⟩

#print axioms feedback_nonvacuous

end ATK.NSSpectralEnergyWindow

