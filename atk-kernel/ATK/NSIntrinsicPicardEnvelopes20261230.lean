
import ATK.NSQuantitativeBandDeficit20261230
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry
namespace ATK.NSSpectralEnergyWindow

/-- Intrinsic upper and lower spectral envelopes at an attained Picard horizon.
The min retains the native decay bound; the max retains the signed-floor origin. -/
noncomputable def picardUpperProfile (D : Dado) (τ : ℝ) (ξ : E3) : ℝ :=
  min (Rad D.M₀ * ((1+‖ξ‖)^4)⁻¹) (‖D.v₀ ξ‖+(2*π*‖ξ‖)*τ*Q 0 D.v₀)

noncomputable def picardLowerProfile (D : Dado) (τ : ℝ) (ξ : E3) : ℝ :=
  max 0 (spectralFloor D τ ξ)

theorem picard_profiles_intrinsic_bounds (D : Dado) {τ : ℝ} (hτ : 0≤τ) (ξ : E3) :
    0≤picardUpperProfile D τ ξ ∧ picardUpperProfile D τ ξ≤Rad D.M₀*((1+‖ξ‖)^4)⁻¹ ∧
    0≤picardLowerProfile D τ ξ ∧ picardLowerProfile D τ ξ≤Rad D.M₀*((1+‖ξ‖)^4)⁻¹ := by
  have hR : 0≤Rad D.M₀ := (Rad_pos _).le
  have hA := Q_nonneg 0 D.v₀
  have hD : D.M₀≤Rad D.M₀ := by unfold Rad; linarith [le_max_left D.M₀ 0,le_max_right D.M₀ 0]
  have hfloor : spectralFloor D τ ξ ≤ ‖D.v₀ ξ‖ := by
    unfold spectralFloor
    have hk := mul_le_mul_of_nonneg_right (hk_le_one D.hc.le hτ ξ) (norm_nonneg (D.v₀ ξ))
    have hb : 0≤(2*π*‖ξ‖)*τ*Q 0 D.v₀ := by positivity
    linarith
  refine ⟨le_min (by positivity) (by positivity),min_le_left _ _,le_max_left _ _,?_⟩
  apply max_le (by positivity)
  exact hfloor.trans ((D.cota.le_inv ξ).trans (mul_le_mul_of_nonneg_right hD (by positivity)))

/-- Both exact envelopes are integrable with all powers through the third
critical moment, using the existing fourth-order Picard tail. -/
theorem integrable_weighted_profile {p : E3 → ℝ} (hp : Measurable p) {R : ℝ}
    (hR : 0≤R) {n : ℕ} (hn : n≤3)
    (hbound : ∀ ξ, 0≤p ξ ∧ p ξ≤R*((1+‖ξ‖)^4)⁻¹) :
    Integrable (fun ξ => ‖ξ‖^n*(p ξ)^2) := by
  have hmajor := (integrable_inv_pow (m:=5) (by decide)).const_mul (R^2)
  apply hmajor.mono' ((continuous_norm.measurable.pow_const n).mul (hp.pow_const 2)).aestronglyMeasurable
  refine Eventually.of_forall fun ξ => ?_
  have h := hbound ξ
  change ‖‖ξ‖^n*(p ξ)^2‖ ≤ R^2*((1+‖ξ‖)^5)⁻¹
  rw [Real.norm_of_nonneg (show 0≤‖ξ‖^n*(p ξ)^2 by positivity)]
  have hbase : 1≤1+‖ξ‖ := by linarith [norm_nonneg ξ]
  have hr : ‖ξ‖^n ≤ (1+‖ξ‖)^3 := (pow_le_pow_left₀ (norm_nonneg _) (by linarith) n).trans
    (pow_le_pow_right₀ hbase hn)
  have hs := pow_le_pow_left₀ h.1 h.2 2
  calc
    ‖ξ‖^n*(p ξ)^2 ≤ (1+‖ξ‖)^3*(R*((1+‖ξ‖)^4)⁻¹)^2 :=
      mul_le_mul hr hs (sq_nonneg _) (by positivity)
    _ = R^2*((1+‖ξ‖)^5)⁻¹ := by field_simp <;> ring

theorem picardUpperProfile_measurable (D : Dado) (τ : ℝ) :
    Measurable (picardUpperProfile D τ) := by
  unfold picardUpperProfile
  exact (measurable_const.mul (((measurable_const.add continuous_norm.measurable).pow_const 4).inv)).min
    (D.cont.norm.measurable.add ((((continuous_norm.measurable.const_mul (2*π)).mul_const τ)).mul_const (Q 0 D.v₀)))

theorem picardLowerProfile_measurable (D : Dado) (τ : ℝ) :
    Measurable (picardLowerProfile D τ) := by
  have hh : Continuous (fun ξ : E3 => hk D.c ξ τ) := by unfold hk; fun_prop
  unfold picardLowerProfile spectralFloor
  exact measurable_const.max ((hh.measurable.mul D.cont.norm.measurable).sub
    (((continuous_norm.measurable.const_mul (2*π)).mul_const τ).mul_const (Q 0 D.v₀)))

/-- Pointwise uniform envelopes on every genuine solution slice before τ. -/
theorem picard_profiles_control_solution {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) (ξ : E3) :
    picardLowerProfile D τ ξ ≤ ‖v (ξ,q)‖ ∧ ‖v (ξ,q)‖ ≤ picardUpperProfile D τ ξ := by
  have hqT : q∈Icc 0 T := ⟨hq.1,hq.2.trans hτ.2⟩
  have hA := Q_nonneg 0 D.v₀
  have hcoef : 0≤2*π*‖ξ‖*Q 0 D.v₀ := by positivity
  have hhk : hk D.c ξ τ ≤ hk D.c ξ q := by
    unfold hk
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hq.2 (show 0≤D.c*‖ξ‖^2 by positivity [D.hc])
    linarith
  have hfloor : spectralFloor D τ ξ≤spectralFloor D q ξ := by
    unfold spectralFloor
    have h := mul_le_mul_of_nonneg_right hhk (norm_nonneg (D.v₀ ξ))
    have h' := mul_le_mul_of_nonneg_left hq.2 hcoef
    nlinarith only [h,h']
  have hlower := hfloor.trans (initial_spectral_residual_bound hv hF ξ hqT)
  constructor
  · exact max_le (norm_nonneg _) hlower
  · apply le_min ((hR q).le_inv ξ)
    have hduh := hv.duhamel (ξ,q)
    rw [duh,clamp_of_mem hqT] at hduh
    have hnorm := norm_add_le (hk D.c ξ q • D.v₀ ξ) (Iduh D.c (Gv v) ξ q)
    rw [←hduh,norm_smul,Real.norm_of_nonneg (hk_pos D.c ξ q).le] at hnorm
    have hheat := mul_le_mul_of_nonneg_right (hk_le_one D.hc.le hq.1 ξ) (norm_nonneg (D.v₀ ξ))
    have hI := duhamel_heat_energy_bound hv hF ξ hqT
    have hI' := mul_le_mul_of_nonneg_left (heatTransfer_bounds D.hc hq.1 ξ).2
      (show 0≤2*π*Q 0 D.v₀ by positivity)
    have htime := mul_le_mul_of_nonneg_left hq.2 hcoef
    nlinarith only [hnorm,hheat,hI,hI',htime]

noncomputable def picardUpperEnstrophy (D : Dado) (τ : ℝ) : ℝ :=
  ∫ ξ, ‖ξ‖^2*(picardUpperProfile D τ ξ)^2

noncomputable def picardLowerThirdMoment (D : Dado) (τ : ℝ) : ℝ :=
  ∫ ξ, ‖ξ‖^3*(picardLowerProfile D τ ξ)^2

/-- Integrated bounds preserve all frequencies, not a finite grid. -/
theorem picard_integrated_envelopes {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) :
    picardLowerThirdMoment D τ ≤ momentPower 3 (fun ξ => v (ξ,q)) ∧
    Q 1 (fun ξ => v (ξ,q)) ≤ picardUpperEnstrophy D τ := by
  have hqT : q∈Icc 0 T := ⟨hq.1,hq.2.trans hτ.2⟩
  have hR0 := (Rad_pos D.M₀).le
  have hL := integrable_weighted_profile (picardLowerProfile_measurable D τ) hR0
    (show (3:ℕ)≤3 by decide) (fun ξ => (picard_profiles_intrinsic_bounds D hτ.1 ξ).2.2)
  have hU := integrable_weighted_profile (picardUpperProfile_measurable D τ) hR0
    (show (2:ℕ)≤3 by decide) (fun ξ => ⟨(picard_profiles_intrinsic_bounds D hτ.1 ξ).1,
      (picard_profiles_intrinsic_bounds D hτ.1 ξ).2.1⟩)
  obtain ⟨C5,hC5⟩ := hF.pesos 5
  have hY := momentPower_integrable (hF.cont_slice hqT) 3 (hC5 q hqT)
  have hE := integrable_Q (m:=4) (k:=1) (by decide) (hF.cont_slice hqT) (hR q)
  constructor
  · unfold picardLowerThirdMoment momentPower
    apply integral_mono hL hY
    intro ξ
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (picard_profiles_intrinsic_bounds D hτ.1 ξ).2.2.1
      (picard_profiles_control_solution hv hF hR hτ hq ξ).1 2) (by positivity)
  · unfold picardUpperEnstrophy Q
    apply integral_mono hE hU
    intro ξ
    simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (picard_profiles_control_solution hv hF hR hτ hq ξ).2 2) (show 0≤‖ξ‖^2 by positivity)

/-- Actual Picard solution is constructed by the kernel. The only inequality
to verify is now an explicit pair of integrals of the initial datum. -/
theorem global_of_intrinsic_picard_envelopes (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {τ η : ℝ}
    (hτ : τ∈Ico 0 (T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀))
    (hη : 0<η) (hηc : η≤4*π^2*ν)
    (hA0 : 0<Q 0 (v0S S))
    (hmargin : 2*π^5*(picardUpperEnstrophy (dadoNS ν hν S) τ)^2 ≤
      (4*π^2*ν-η)^2*picardLowerThirdMoment (dadoNS ν hν S) τ)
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
  obtain ⟨hY,hE⟩ := picard_integrated_envelopes hv hF hR (Ico_subset_Icc_self hτ) hq
  have hE' := pow_le_pow_left₀ (Q_nonneg 1 (fun ξ => v (ξ,q))) hE 2
  have hmul := mul_le_mul_of_nonneg_left hE' (show 0≤2*π^5 by positivity)
  exact hmul.trans (hmargin.trans (mul_le_mul_of_nonneg_left hY (sq_nonneg _)))

#print axioms picard_profiles_intrinsic_bounds
#print axioms integrable_weighted_profile
#print axioms picardUpperProfile_measurable
#print axioms picardLowerProfile_measurable
#print axioms picard_profiles_control_solution
#print axioms picard_integrated_envelopes
#print axioms global_of_intrinsic_picard_envelopes

/-- At the initial time the intrinsic envelopes recover the original profile
exactly, rather than replacing it by the Picard norm. -/
theorem picard_profiles_initial (D : Dado) (ξ : E3) :
    picardUpperProfile D 0 ξ=‖D.v₀ ξ‖ ∧ picardLowerProfile D 0 ξ=‖D.v₀ ξ‖ := by
  have hD : D.M₀≤Rad D.M₀ := by unfold Rad; linarith [le_max_left D.M₀ 0,le_max_right D.M₀ 0]
  have h := (D.cota.le_inv ξ).trans (mul_le_mul_of_nonneg_right hD (show 0≤((1+‖ξ‖)^4)⁻¹ by positivity))
  constructor
  · simpa [picardUpperProfile] using min_eq_right h
  · simp [picardLowerProfile,spectralFloor,hk,norm_nonneg]

/-- A dominated convergence estimate for the complete weighted profile,
preserving the exact limit from the positive time half-axis. -/
theorem tendsto_integrated_picard_profile (p : ℝ → E3 → ℝ) (R : ℝ) {n : ℕ} (hn : n≤3)
    (hp : ∀ τ, Measurable (p τ))
    (hb : ∀ τ≥0, ∀ ξ, 0≤p τ ξ ∧ p τ ξ≤R*((1+‖ξ‖)^4)⁻¹)
    (hc : ∀ ξ, Continuous (fun τ => p τ ξ)) :
    Tendsto (fun τ => ∫ ξ, ‖ξ‖^n*(p τ ξ)^2) (𝓝[≥] (0:ℝ))
      (𝓝 (∫ ξ, ‖ξ‖^n*(p 0 ξ)^2)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ : E3 => R^2*((1+‖ξ‖)^5)⁻¹)
  · exact Eventually.of_forall (fun τ => ((continuous_norm.measurable.pow_const n).mul ((hp τ).pow_const 2)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin (s:=Ici (0:ℝ))] with τ hτ
    exact Eventually.of_forall (fun ξ => by
      have h := hb τ hτ ξ
      rw [Real.norm_of_nonneg (show 0≤‖ξ‖^n*(p τ ξ)^2 by positivity)]
      have hbase : 1≤1+‖ξ‖ := by linarith [norm_nonneg ξ]
      have hr : ‖ξ‖^n ≤ (1+‖ξ‖)^3 := (pow_le_pow_left₀ (norm_nonneg _) (by linarith) n).trans
        (pow_le_pow_right₀ hbase hn)
      have hs := pow_le_pow_left₀ h.1 h.2 2
      calc
        _ ≤ (1+‖ξ‖)^3*(R*((1+‖ξ‖)^4)⁻¹)^2 := mul_le_mul hr hs (sq_nonneg _) (by positivity)
        _ = _ := by field_simp)
  · exact (integrable_inv_pow (m:=5) (by decide)).const_mul (R^2)
  · exact Eventually.of_forall (fun ξ => by
      have he : Continuous (fun τ => ‖ξ‖^n*(p τ ξ)^2) :=
        continuous_const.mul ((hc ξ).pow 2)
      exact he.continuousAt.continuousWithinAt)

theorem picard_envelope_limits (D : Dado) :
    Tendsto (picardUpperEnstrophy D) (𝓝[≥] (0:ℝ)) (𝓝 (Q 1 D.v₀)) ∧
    Tendsto (picardLowerThirdMoment D) (𝓝[≥] (0:ℝ)) (𝓝 (momentPower 3 D.v₀)) := by
  have hu := tendsto_integrated_picard_profile (picardUpperProfile D) (Rad D.M₀)
    (show (2:ℕ)≤3 by decide) (picardUpperProfile_measurable D)
    (fun τ hτ ξ => ⟨(picard_profiles_intrinsic_bounds D hτ ξ).1,(picard_profiles_intrinsic_bounds D hτ ξ).2.1⟩)
    (fun ξ => by unfold picardUpperProfile; fun_prop)
  have hl := tendsto_integrated_picard_profile (picardLowerProfile D) (Rad D.M₀)
    (show (3:ℕ)≤3 by decide) (picardLowerProfile_measurable D)
    (fun τ hτ ξ => (picard_profiles_intrinsic_bounds D hτ ξ).2.2)
    (fun ξ => by unfold picardLowerProfile spectralFloor hk; fun_prop)
  constructor
  · unfold picardUpperEnstrophy Q
    simpa only [(picard_profiles_initial D _).1] using hu
  · unfold picardLowerThirdMoment momentPower
    simpa only [(picard_profiles_initial D _).2] using hl

#print axioms picard_profiles_initial
#print axioms tendsto_integrated_picard_profile
#print axioms picard_envelope_limits


/-- Strict intrinsic moment margin at initial time produces a genuinely
positive Picard window on which the envelope inequality holds; no trajectory
or time-dependent hypothesis is supplied. -/
theorem exists_intrinsic_envelope_margin (D : Dado)
    (hinit : 2*π^5*(Q 1 D.v₀)^2 < D.c^2*momentPower 3 D.v₀)
    (hY : 0<momentPower 3 D.v₀) :
    ∃ η τ : ℝ, 0<η ∧ η<D.c ∧ τ∈Ioo 0 (T₀ D.c D.M₀) ∧
      2*π^5*(picardUpperEnstrophy D τ)^2 ≤ (D.c-η)^2*picardLowerThirdMoment D τ := by
  let Y := momentPower 3 D.v₀
  let E := Q 1 D.v₀
  let z := sqrt (2*π^5*E^2/Y)
  have hz0 : 0≤z := sqrt_nonneg _
  have hzsq : z^2=2*π^5*E^2/Y := sq_sqrt (by positivity)
  have hzlt : z < D.c := by
    apply (sq_lt_sq₀ hz0 D.hc.le).mp
    rw [hzsq]
    exact (div_lt_iff₀ hY).2 hinit
  let η := (D.c-z)/2
  have hη : 0<η := by unfold η; linarith
  have hηc : η<D.c := by unfold η; linarith [D.hc]
  have hgap : z<D.c-η := by unfold η; linarith
  have hp := pow_lt_pow_left₀ hgap hz0 (by decide : (2:ℕ)≠0)
  have hs : 2*π^5*E^2 < (D.c-η)^2*Y := by
    rw [hzsq] at hp
    exact (div_lt_iff₀ hY).mp hp
  obtain ⟨hu,hl⟩ := picard_envelope_limits D
  have htend := ((tendsto_const_nhds (x:=((D.c-η)^2))).mul hl).sub
    ((tendsto_const_nhds (x:=2*π^5)).mul (hu.pow 2))
  have he : ∀ᶠ τ in 𝓝[≥] (0:ℝ),
      0<(D.c-η)^2*picardLowerThirdMoment D τ-2*π^5*(picardUpperEnstrophy D τ)^2 :=
    htend.eventually_const_lt (sub_pos.mpr hs)
  have he' : ∀ᶠ τ in 𝓝[>] (0:ℝ),
      0<(D.c-η)^2*picardLowerThirdMoment D τ-2*π^5*(picardUpperEnstrophy D τ)^2 :=
    he.filter_mono (nhdsWithin_mono (0:ℝ) Ioi_subset_Ici_self)
  have hT : 0<T₀ D.c D.M₀ := T₀_pos D.hc D.M₀
  have hτT : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ<T₀ D.c D.M₀ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ τ in 𝓝 (0:ℝ),τ<T₀ D.c D.M₀ from isOpen_Iio.mem_nhds hT)
  have hτpos : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0<τ := self_mem_nhdsWithin
  letI : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨τ,hτ,htp,htT⟩ := (he'.and (hτpos.and hτT)).exists
  exact ⟨η,τ,hη,hηc,⟨htp,htT⟩,by linarith⟩

#print axioms exists_intrinsic_envelope_margin

end ATK.NSSpectralEnergyWindow

