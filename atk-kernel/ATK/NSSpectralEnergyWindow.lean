import ATK.NSEnergySafeEntry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry

namespace ATK.NSSpectralEnergyWindow

/-- The genuine bilinear Duhamel term has a pointwise energy bound, with no
Wiener norm and no high-frequency Sobolev norm in the estimate. -/
theorem norm_Bq_le_energy {f : E3 → C3} (hf : Continuous f) {Y : ℝ}
    (hY : Cota 4 Y f) (ξ : E3) :
    ‖Bq f ξ‖ ≤ 2*π*‖ξ‖*Q 0 f := by
  have hsq : Integrable (fun η => ‖f η‖^2) := by
    simpa using integrable_Q (m:=4) (k:=0) (by decide) hf hY
  have hsq' : Integrable (fun η => ‖f (ξ-η)‖^2) := hsq.comp_sub_left ξ
  have hconv := integrable_conv (f:=fun ζ => ‖f ζ‖) (g:=fun ζ => ‖f ζ‖)
    hf.norm.aestronglyMeasurable hf.norm.aestronglyMeasurable
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hY hY ξ
  have hI : (∫ η, ‖f (ξ-η)‖*‖f η‖) ≤ Q 0 f := by
    calc
      _ ≤ ∫ η, (‖f (ξ-η)‖^2+‖f η‖^2)/2 := by
        exact integral_mono hconv ((hsq'.add hsq).div_const 2)
          (fun η => by nlinarith [sq_nonneg (‖f (ξ-η)‖-‖f η‖)])
      _ = Q 0 f := by
        rw [integral_div,integral_add hsq' hsq,
          integral_sub_left_eq_self (fun η => ‖f η‖^2) volume ξ]
        unfold Q
        simp
  have hnl := norm_nl_le_conv hf hf hY hY ξ
  have hB := norm_Bq_le_nl f ξ
  calc
    ‖Bq f ξ‖ ≤ 2*π*‖nl f f ξ‖ := hB
    _ ≤ 2*π*(‖ξ‖ * ∫ η, ‖f (ξ-η)‖*‖f η‖) :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    _ ≤ 2*π*‖ξ‖*Q 0 f := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left hI (by positivity)

/-- A time-dependent energy-only budget for the genuine Duhamel integral.
The nonlinear residual is retained as a vector rather than set to zero. -/
theorem duhamel_energy_bound {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v) (ξ : E3)
    {t : ℝ} (ht : t∈Icc 0 T) :
    ‖Iduh D.c (Gv v) ξ t‖ ≤ 2*π*‖ξ‖ * ∫ s in (0:ℝ)..t, Q 0 (fun η => v (η,s)) := by
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hcont := (continuousOn_Q hF 0).mono hsub
  have hcontG : ContinuousOn (fun s => hk D.c ξ (t-s)*‖Gv v (ξ,s)‖) (Icc 0 t) := by
    have h1 : Continuous (fun s : ℝ => hk D.c ξ (t-s)) := by unfold hk; fun_prop
    have h2 : ContinuousOn (fun s : ℝ => ‖Gv v (ξ,s)‖) (Icc 0 t) := by
      rw [Gv_eq_Bil]
      have hb := (Suave.reg0 (hF.suave_Bil 0))
      -- continuity in space and time is supplied by the actual solution
      have hc : Continuous (Gv v) := by
        obtain ⟨R,hR⟩ := hv.cota
        exact continuous_Bq_param hv.cont hR
      exact (hc.norm.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact h1.continuousOn.mul h2
  have hI : IntervalIntegrable (fun s => hk D.c ξ (t-s)*‖Gv v (ξ,s)‖) volume 0 t :=
    (hcontG.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hJ : IntervalIntegrable (fun s => (2*π*‖ξ‖)*Q 0 (fun η => v (η,s))) volume 0 t :=
    ((hcont.const_mul _).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  calc
    _ ≤ ∫ s in (0:ℝ)..t, hk D.c ξ (t-s)*‖Gv v (ξ,s)‖ :=
      norm_Iduh_le_int _ _ ht.1
    _ ≤ ∫ s in (0:ℝ)..t, (2*π*‖ξ‖)*Q 0 (fun η => v (η,s)) := by
      refine intervalIntegral.integral_mono_on ht.1 hI hJ fun s hs => ?_
      have hs' := hsub hs
      obtain ⟨Y,hY⟩ := hF.pesos_slice hs' 4
      have hB := norm_Bq_le_energy (hF.cont_slice hs') hY ξ
      have hk1 := hk_le_one D.hc.le (sub_nonneg.mpr hs.2) ξ
      calc
        hk D.c ξ (t-s)*‖Gv v (ξ,s)‖ ≤ 1*‖Gv v (ξ,s)‖ :=
          mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
        _ ≤ (2*π*‖ξ‖)*Q 0 (fun η => v (η,s)) := by simpa [Gv] using hB
    _ = _ := intervalIntegral.integral_const_mul _ _

#print axioms norm_Bq_le_energy
#print axioms duhamel_energy_bound


/-- Uniform pointwise residual from the actual Fourier solution, not from
an abstract energy-enstrophy trajectory. -/
theorem spectral_residual_bound {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v) (ξ : E3)
    {t : ℝ} (ht : t∈Icc 0 T) :
    hk D.c ξ t*‖D.v₀ ξ‖ -
      (2*π*‖ξ‖)*(∫ s in (0:ℝ)..t, Q 0 (fun η => v (η,s))) ≤ ‖v (ξ,t)‖ := by
  have hD := hv.duhamel (ξ,t)
  rw [duh,clamp_of_mem ht] at hD
  have heq : v (ξ,t)-Iduh D.c (Gv v) ξ t = hk D.c ξ t • D.v₀ ξ := by
    conv_lhs => rw [hD]
    abel
  have hnorm := norm_sub_le (v (ξ,t)) (Iduh D.c (Gv v) ξ t)
  rw [heq,norm_smul,Real.norm_of_nonneg (hk_pos D.c ξ t).le] at hnorm
  linarith [duhamel_energy_bound hv hF ξ ht]

/-- The residual is bounded below by an expression depending only on the
initial datum and time, using the exact energy identity. -/
theorem initial_spectral_residual_bound {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v) (ξ : E3)
    {t : ℝ} (ht : t∈Icc 0 T) :
    hk D.c ξ t*‖D.v₀ ξ‖ - (2*π*‖ξ‖)*t*Q 0 D.v₀ ≤ ‖v (ξ,t)‖ := by
  have hanti : AntitoneOn (fun s => Q 0 (fun η => v (η,s))) (Icc 0 T) := by
    refine antitoneOn_of_deriv (fun s hs => energy_derivative_exact hF hs) ?_
    intro s hs
    have hp := mul_nonneg (show 0≤2*D.c by positivity [D.hc]) (Q_nonneg 1 (fun η => v (η,s)))
    linarith
  have hinit : (fun η => v (η,0)) = D.v₀ := funext fun η => sol_zero (ht.1.trans ht.2) hv η
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hI : IntervalIntegrable (fun s => Q 0 (fun η => v (η,s))) volume 0 t :=
    ((continuousOn_Q hF 0).mono (by rw [uIcc_of_le ht.1]; exact hsub)).intervalIntegrable
  have hbound : (∫ s in (0:ℝ)..t, Q 0 (fun η => v (η,s))) ≤ t*Q 0 D.v₀ := by
    calc
      _ ≤ ∫ s in (0:ℝ)..t, Q 0 D.v₀ := by
        refine intervalIntegral.integral_mono_on ht.1 hI intervalIntegrable_const fun s hs => ?_
        have hh := hanti ⟨le_rfl,ht.1.trans ht.2⟩ (hsub hs) hs.1
        change Q 0 (fun η => v (η,s)) ≤ Q 0 (fun η => v (η,0)) at hh
        rwa [hinit] at hh
      _ = _ := by simp [intervalIntegral.integral_const]
  have hh := mul_le_mul_of_nonneg_left hbound (show 0≤2*π*‖ξ‖ by positivity)
  have h0 := spectral_residual_bound hv hF ξ ht
  rw [mul_assoc] 
  linarith

/-- Signed spectral floor: the exact initial heat profile minus the
nonlinear energy budget. We keep the sign, and only use a positive lower
bound over an explicitly measurable region. -/
noncomputable def spectralFloor (D : Dado) (t : ℝ) (ξ : E3) : ℝ :=
  hk D.c ξ t*‖D.v₀ ξ‖ - (2*π*‖ξ‖)*t*Q 0 D.v₀

/-- A finite-measure frequency band supplies an explicit strictly positive
lower bound on kinetic energy, derived from the actual equation. -/
theorem kinetic_floor_of_band {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    {t : ℝ} (ht : t∈Icc 0 T) {B : Set E3} (hB : MeasurableSet B)
    (hfinite : volume B<⊤) {m : ℝ} (hm : 0≤m)
    (hfloor : ∀ ξ∈B, m≤spectralFloor D t ξ) :
    m^2*(volume B).toReal ≤ Q 0 (fun ξ => v (ξ,t)) := by
  obtain ⟨Y,hY⟩ := hF.pesos_slice ht 4
  have hI : Integrable (fun ξ => ‖v (ξ,t)‖^2) := by
    simpa using integrable_Q (m:=4) (k:=0) (by decide) (hF.cont_slice ht) hY
  have hconst : IntegrableOn (fun _ : E3 => m^2) B := integrableOn_const hfinite.ne
  have hpoint : ∀ ξ ∈ B, m^2≤‖v (ξ,t)‖^2 := by
    intro ξ hξ
    exact pow_le_pow_left₀ hm ((hfloor ξ hξ).trans (initial_spectral_residual_bound hv hF ξ ht)) 2
  calc
    m^2*(volume B).toReal = ∫ ξ in B, m^2 := by rw [setIntegral_const]; simp [Measure.real,mul_comm]
    _ ≤ ∫ ξ in B, ‖v (ξ,t)‖^2 :=
      setIntegral_mono_on hconst hI.integrableOn hB hpoint
    _ ≤ ∫ ξ, ‖v (ξ,t)‖^2 :=
      setIntegral_le_integral hI (Eventually.of_forall fun _ => by positivity)
    _ = _ := by simp [Q]

/-- Direct production of the exact attained energy-window witness. -/
theorem energy_window_of_spectral_band (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T) {v : E3 × ℝ → C3}
    (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    {t : ℝ} (ht : t∈Ico 0 T) {B : Set E3} (hB : MeasurableSet B)
    (hfinite : volume B<⊤) {m : ℝ} (hm : 0≤m)
    (hfloor : ∀ ξ∈B, m≤spectralFloor (dadoNS ν hν S) t ξ)
    (hbudget : (Q 0 (v0S S))^2 < (m^2*(volume B).toReal)^2+
      4*(4*π^2*ν)*(κ (4*π^2*ν))^2*t) :
    (Q 0 (fun ξ => v (ξ,0)))^2 <
      (Q 0 (fun ξ => v (ξ,t)))^2+4*(4*π^2*ν)*(κ (4*π^2*ν))^2*t := by
  have hF := solF_of_sol hν hT hv hd hh
  have hlow := kinetic_floor_of_band hv hF (Ico_subset_Icc_self ht) hB hfinite hm hfloor
  have hlow' := pow_le_pow_left₀ (show 0≤m^2*(volume B).toReal by positivity) hlow 2
  have hinit : (fun ξ => v (ξ,0)) = (v0S S : E3 → C3) := funext fun ξ => sol_zero hT.le hv ξ
  rw [hinit]
  linarith

/-- The global criterion now has an initial-data-only sufficient test,
once the time is already attained by a genuine solution. -/
theorem global_of_spectral_band (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T) {v : E3 × ℝ → C3}
    (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    {t : ℝ} (ht : t∈Ico 0 T) {B : Set E3} (hB : MeasurableSet B)
    (hfinite : volume B<⊤) {m : ℝ} (hm : 0≤m)
    (hfloor : ∀ ξ∈B, m≤spectralFloor (dadoNS ν hν S) t ξ)
    (hbudget : (Q 0 (v0S S))^2 < (m^2*(volume B).toReal)^2+
      4*(4*π^2*ν)*(κ (4*π^2*ν))^2*t) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  apply global_of_energy_window ν hν S hdiv hT hv hd hh (s:=0) (t:=t) le_rfl ht.1 ht.2
  rw [sub_zero]
  exact energy_window_of_spectral_band ν hν S hdiv hT hv hd hh ht hB hfinite hm hfloor hbudget

/-- The Picard construction supplies the required horizon on its own.
Hence the certificate requires only intrinsic initial Fourier data:
the time is strictly inside the already proved Picard interval. -/
theorem global_of_picard_spectral_band (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {t : ℝ}
    (ht : t∈Ico 0 (T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀))
    {B : Set E3} (hB : MeasurableSet B) (hfinite : volume B<⊤)
    {m : ℝ} (hm : 0≤m)
    (hfloor : ∀ ξ∈B, m≤spectralFloor (dadoNS ν hν S) t ξ)
    (hbudget : (Q 0 (v0S S))^2 < (m^2*(volume B).toReal)^2+
      4*(4*π^2*ν)*(κ (4*π^2*ν))^2*t) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  let D := dadoNS ν hν S
  have hD : DadoSim D := ⟨ip_v0 S hdiv,herm_v0 S⟩
  obtain ⟨v,hv,hd,hh⟩ := ext_local hD
  exact global_of_spectral_band ν hν S hdiv (T₀_pos D.hc D.M₀) hv hd hh ht hB hfinite hm hfloor hbudget

/-- Intrinsic initial-data certificate, no new unknown physical parameter. -/
def PicardBandCertificate (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3) : Prop :=
  ∃ t : ℝ, t ∈ Ico 0 (T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀) ∧
    ∃ B : Set E3, MeasurableSet B ∧ volume B<⊤ ∧ ∃ m : ℝ, 0≤m ∧
      (∀ ξ∈B, m≤spectralFloor (dadoNS ν hν S) t ξ) ∧
      (Q 0 (v0S S))^2 < (m^2*(volume B).toReal)^2+
        4*(4*π^2*ν)*(κ (4*π^2*ν))^2*t

theorem picard_band_produces_window (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) (h : PicardBandCertificate ν hν S) :
    ∃ T : ℝ, 0 < T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p) = 0) ∧
      (∀ ξ t, v (-ξ,t) = cj (v (ξ,t))) ∧
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t < T ∧
        (Q 0 (fun ξ => v (ξ,s)))^2 <
          (Q 0 (fun ξ => v (ξ,t)))^2 +
            4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s) := by
  obtain ⟨t,ht,B,hB,hfinite,m,hm,hfloor,hbudget⟩ := h
  let D := dadoNS ν hν S
  let T := T₀ D.c D.M₀
  have hD : DadoSim D := ⟨ip_v0 S hdiv,herm_v0 S⟩
  have hT := T₀_pos D.hc D.M₀
  obtain ⟨v,hv,hd,hh⟩ := ext_local hD
  refine ⟨T,hT,v,hv,hd,hh,0,t,le_rfl,ht.1,ht.2,?_⟩
  rw [sub_zero]
  exact energy_window_of_spectral_band ν hν S hdiv hT hv hd hh ht hB hfinite hm hfloor hbudget

/-- Remaining high data only: the initial-data certificate is now discharged
by a theorem, rather than made into another independent hypothesis. -/
def HighDataNoSpectralBand : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3), (∀ x, div S x = 0) →
    (S : E3 → E3) ≠ (fun _ => 0) →
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S →
    T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ <
      safeTime (4*π^2*ν) (Q 0 (v0S S)) →
    ¬ PicardBandCertificate ν hν S →
    ∃ T : ℝ, 0 < T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p) = 0) ∧
      (∀ ξ t, v (-ξ,t) = cj (v (ξ,t))) ∧
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t < T ∧
        (Q 0 (fun ξ => v (ξ,s)))^2 <
          (Q 0 (fun ξ => v (ξ,t)))^2 +
            4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s)

theorem high_data_window_iff_no_spectral_band : HighDataEnergyWindow ↔ HighDataNoSpectralBand := by
  constructor
  · intro h ν hν S hdiv hz hsmall hp _
    exact h ν hν S hdiv hz hsmall hp
  · intro h ν hν S hdiv hz hsmall hp
    by_cases hb : PicardBandCertificate ν hν S
    · exact picard_band_produces_window ν hν S hdiv hb
    · exact h ν hν S hdiv hz hsmall hp hb

theorem O3_iff_no_spectral_band :
    EnstrophyAPrioriBound modeloNS ↔ HighDataNoSpectralBand :=
  O3_iff_high_data_energy_window.trans high_data_window_iff_no_spectral_band

#print axioms spectral_residual_bound
#print axioms initial_spectral_residual_bound
#print axioms kinetic_floor_of_band
#print axioms energy_window_of_spectral_band
#print axioms global_of_spectral_band
#print axioms global_of_picard_spectral_band
#print axioms picard_band_produces_window
#print axioms high_data_window_iff_no_spectral_band
#print axioms O3_iff_no_spectral_band


/-- Exact heat-transfer factor at a frequency. The value at the origin is
an exact structural zero of the integral, not an undefined 0/0 limit. -/
noncomputable def heatTransfer (c t : ℝ) (ξ : E3) : ℝ :=
  (1-hk c ξ t)/(c*‖ξ‖)

theorem heatTransfer_zero (c t : ℝ) : heatTransfer c t 0=0 := by
  simp [heatTransfer,hk]

theorem heatTransfer_eq_integral {c : ℝ} (hc : 0<c) (t : ℝ) (ξ : E3) :
    heatTransfer c t ξ = ∫ s in (0:ℝ)..t, ‖ξ‖*hk c ξ (t-s) := by
  by_cases hz : ξ=0
  · simp [hz,heatTransfer_zero]
  have hn : 0<‖ξ‖ := norm_pos_iff.mpr hz
  have hA : 0<c*‖ξ‖^2 := by positivity
  rw [intervalIntegral.integral_const_mul]
  unfold heatTransfer hk
  rw [integral_heat hA]
  field_simp [hc.ne',hn.ne']

theorem heatTransfer_bounds {c t : ℝ} (hc : 0<c) (ht : 0≤t) (ξ : E3) :
    0≤heatTransfer c t ξ ∧ heatTransfer c t ξ≤‖ξ‖*t := by
  rw [heatTransfer_eq_integral hc]
  have hcont : Continuous (fun s : ℝ => ‖ξ‖*hk c ξ (t-s)) := by unfold hk; fun_prop
  constructor
  · exact intervalIntegral.integral_nonneg ht (fun s _ => mul_nonneg (norm_nonneg _) (hk_pos c ξ _).le)
  · calc
      _ ≤ ∫ s in (0:ℝ)..t, ‖ξ‖ := by
        refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable _ _)
          intervalIntegrable_const fun s hs => ?_
        simpa using mul_le_mul_of_nonneg_left (hk_le_one hc.le (sub_nonneg.mpr hs.2) ξ) (norm_nonneg ξ)
      _ = _ := by simp [intervalIntegral.integral_const,mul_comm]

/-- Keep the heat factor in the nonlinear residual budget, instead of
discarding it by its upper bound one. -/
theorem duhamel_heat_energy_bound {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v) (ξ : E3)
    {t : ℝ} (ht : t∈Icc 0 T) :
    ‖Iduh D.c (Gv v) ξ t‖ ≤ 2*π*Q 0 D.v₀*heatTransfer D.c t ξ := by
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hanti : AntitoneOn (fun s => Q 0 (fun η => v (η,s))) (Icc 0 T) := by
    refine antitoneOn_of_deriv (fun s hs => energy_derivative_exact hF hs) ?_
    intro s hs
    have hp := mul_nonneg (show 0≤2*D.c by positivity [D.hc]) (Q_nonneg 1 (fun η => v (η,s)))
    linarith
  have hinit : (fun η => v (η,0)) = D.v₀ := funext fun η => sol_zero (ht.1.trans ht.2) hv η
  have hcG : Continuous (Gv v) := by
    obtain ⟨R,hR⟩ := hv.cota
    exact continuous_Bq_param hv.cont hR
  have hkcont : Continuous (fun s : ℝ => hk D.c ξ (t-s)) := by unfold hk; fun_prop
  have hI : IntervalIntegrable (fun s => hk D.c ξ (t-s)*‖Gv v (ξ,s)‖) volume 0 t :=
    (hkcont.mul (hcG.norm.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have hJ : IntervalIntegrable (fun s => (2*π*Q 0 D.v₀)*(‖ξ‖*hk D.c ξ (t-s))) volume 0 t :=
    (continuous_const.mul (continuous_const.mul hkcont)).intervalIntegrable _ _
  calc
    _ ≤ ∫ s in (0:ℝ)..t, hk D.c ξ (t-s)*‖Gv v (ξ,s)‖ :=
      norm_Iduh_le_int _ _ ht.1
    _ ≤ ∫ s in (0:ℝ)..t, (2*π*Q 0 D.v₀)*(‖ξ‖*hk D.c ξ (t-s)) := by
      refine intervalIntegral.integral_mono_on ht.1 hI hJ fun s hs => ?_
      have hs' := hsub hs
      obtain ⟨Y,hY⟩ := hF.pesos_slice hs' 4
      have hB := norm_Bq_le_energy (hF.cont_slice hs') hY ξ
      have hQ := hanti ⟨le_rfl,ht.1.trans ht.2⟩ hs' hs.1
      change Q 0 (fun η => v (η,s))≤Q 0 (fun η => v (η,0)) at hQ
      rw [hinit] at hQ
      have hB' : ‖Gv v (ξ,s)‖ ≤ 2*π*‖ξ‖*Q 0 D.v₀ :=
        hB.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
      calc
        _ ≤ hk D.c ξ (t-s)*(2*π*‖ξ‖*Q 0 D.v₀) :=
          mul_le_mul_of_nonneg_left hB' (hk_pos D.c ξ _).le
        _ = _ := by ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,←heatTransfer_eq_integral D.hc]

/-- Signed floor retaining the frequency-dependent heat-transfer factor. -/
noncomputable def weightedSpectralFloor (D : Dado) (t : ℝ) (ξ : E3) : ℝ :=
  hk D.c ξ t*‖D.v₀ ξ‖ - (2*π*Q 0 D.v₀)*heatTransfer D.c t ξ

theorem weighted_floor_dominates {D : Dado} {t : ℝ} (ht : 0≤t) (ξ : E3) :
    spectralFloor D t ξ≤weightedSpectralFloor D t ξ := by
  unfold spectralFloor weightedSpectralFloor
  have h := mul_le_mul_of_nonneg_left (heatTransfer_bounds D.hc ht ξ).2
    (show 0≤2*π*Q 0 D.v₀ by positivity [Q_nonneg 0 D.v₀])
  linarith

theorem weighted_spectral_residual_bound {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v) (ξ : E3)
    {t : ℝ} (ht : t∈Icc 0 T) :
    weightedSpectralFloor D t ξ≤‖v (ξ,t)‖ := by
  have hD := hv.duhamel (ξ,t)
  rw [duh,clamp_of_mem ht] at hD
  have heq : v (ξ,t)-Iduh D.c (Gv v) ξ t = hk D.c ξ t • D.v₀ ξ := by
    conv_lhs => rw [hD]
    abel
  have hnorm := norm_sub_le (v (ξ,t)) (Iduh D.c (Gv v) ξ t)
  rw [heq,norm_smul,Real.norm_of_nonneg (hk_pos D.c ξ t).le] at hnorm
  unfold weightedSpectralFloor
  linarith [duhamel_heat_energy_bound hv hF ξ ht]

/-- The domain of the integral is the actual positive region of the signed
floor, not a handpicked ball nor a truncated terminal value. -/
def positiveFloorRegion (D : Dado) (t : ℝ) : Set E3 :=
  {ξ | 0≤weightedSpectralFloor D t ξ}

theorem weightedFloor_measurable (D : Dado) (t : ℝ) :
    Measurable (weightedSpectralFloor D t) := by
  have hh : Continuous (fun ξ : E3 => hk D.c ξ t) := by unfold hk; fun_prop
  have hn : Measurable (fun ξ : E3 => ‖ξ‖) := continuous_norm.measurable
  have hf : Measurable (heatTransfer D.c t) := by
    unfold heatTransfer
    exact (measurable_const.sub hh.measurable).div (hn.const_mul _)
  unfold weightedSpectralFloor
  exact (hh.measurable.mul D.cont.norm.measurable).sub (hf.const_mul _)

theorem positiveFloorRegion_measurable (D : Dado) (t : ℝ) :
    MeasurableSet (positiveFloorRegion D t) :=
  measurableSet_le measurable_const (weightedFloor_measurable D t)

noncomputable def integratedSpectralFloor (D : Dado) (t : ℝ) : ℝ :=
  ∫ ξ in positiveFloorRegion D t, (weightedSpectralFloor D t ξ)^2

/-- Integrability determined entirely by the initial Schwartz datum's
finite energy, without knowing any later evolution. -/
theorem integrated_floor_integrable {D : Dado} {t : ℝ} (ht : 0≤t) :
    IntegrableOn (fun ξ => (weightedSpectralFloor D t ξ)^2) (positiveFloorRegion D t) := by
  have hi : Integrable (fun ξ => ‖D.v₀ ξ‖^2) := by
    simpa using integrable_Q (m:=4) (k:=0) (by decide) D.cont D.cota
  apply hi.integrableOn.mono' ((weightedFloor_measurable D t).pow_const 2).aestronglyMeasurable
  refine (ae_restrict_iff' (positiveFloorRegion_measurable D t)).2
    (Eventually.of_forall fun ξ hξ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (show 0≤weightedSpectralFloor D t ξ from hξ)
  unfold weightedSpectralFloor
  have hpos : 0≤(2*π*Q 0 D.v₀)*heatTransfer D.c t ξ :=
    mul_nonneg (by positivity [Q_nonneg 0 D.v₀]) (heatTransfer_bounds D.hc ht ξ).1
  have hh := mul_le_mul_of_nonneg_right (hk_le_one D.hc.le ht ξ) (norm_nonneg (D.v₀ ξ))
  linarith

theorem integrated_floor_nonneg (D : Dado) (t : ℝ) :
    0≤ integratedSpectralFloor D t := by
  unfold integratedSpectralFloor
  exact integral_nonneg fun _ => sq_nonneg _

/-- A canonical, parameter-free lower bound on genuine kinetic energy. -/
theorem kinetic_floor_integrated {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v) {t : ℝ} (ht : t∈Icc 0 T) :
    integratedSpectralFloor D t≤Q 0 (fun ξ => v (ξ,t)) := by
  obtain ⟨Y,hY⟩ := hF.pesos_slice ht 4
  have hI : Integrable (fun ξ => ‖v (ξ,t)‖^2) := by
    simpa using integrable_Q (m:=4) (k:=0) (by decide) (hF.cont_slice ht) hY
  unfold integratedSpectralFloor
  calc
    _ ≤ ∫ ξ in positiveFloorRegion D t, ‖v (ξ,t)‖^2 :=
      setIntegral_mono_on (integrated_floor_integrable ht.1) hI.integrableOn
        (positiveFloorRegion_measurable D t)
        (fun ξ hξ => pow_le_pow_left₀ hξ (weighted_spectral_residual_bound hv hF ξ ht) 2)
    _ ≤ ∫ ξ, ‖v (ξ,t)‖^2 :=
      setIntegral_le_integral hI (Eventually.of_forall fun _ => by positivity)
    _ = _ := by simp [Q]

/-- Every previously admissible band's lower bound is dominated by this
single intrinsic integral. No new choices of band or margin are needed. -/
theorem band_floor_le_integrated {D : Dado} {t : ℝ} (ht : 0≤t) {B : Set E3}
    (hB : MeasurableSet B) (hfin : volume B<⊤) {m : ℝ} (hm : 0≤m)
    (hfloor : ∀ ξ∈B, m≤spectralFloor D t ξ) :
    m^2*(volume B).toReal≤ integratedSpectralFloor D t := by
  have hsub : B⊆positiveFloorRegion D t := fun ξ hξ =>
    hm.trans ((hfloor ξ hξ).trans (weighted_floor_dominates ht ξ))
  have hi := integrated_floor_integrable (D:=D) ht
  have hc : IntegrableOn (fun _ : E3 => m^2) B := integrableOn_const hfin.ne
  calc
    m^2*(volume B).toReal = ∫ ξ in B, m^2 := by rw [setIntegral_const]; simp [Measure.real,mul_comm]
    _ ≤ ∫ ξ in B, (weightedSpectralFloor D t ξ)^2 :=
      setIntegral_mono_on hc (hi.mono_set hsub) hB
        (fun ξ hξ => pow_le_pow_left₀ hm ((hfloor ξ hξ).trans (weighted_floor_dominates ht ξ)) 2)
    _ ≤ integratedSpectralFloor D t := by
      unfold integratedSpectralFloor
      exact setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)

#print axioms heatTransfer_zero
#print axioms heatTransfer_eq_integral
#print axioms heatTransfer_bounds
#print axioms duhamel_heat_energy_bound
#print axioms weighted_floor_dominates
#print axioms weighted_spectral_residual_bound
#print axioms integrated_floor_integrable
#print axioms integrated_floor_nonneg
#print axioms kinetic_floor_integrated
#print axioms band_floor_le_integrated


/-- The qualified initial limit is the exact initial energy, not an
arbitrarily chosen lower bound. -/
theorem integrated_floor_initial (D : Dado) :
    integratedSpectralFloor D 0=Q 0 D.v₀ := by
  have he : ∀ ξ, weightedSpectralFloor D 0 ξ=‖D.v₀ ξ‖ := by
    intro ξ
    simp [weightedSpectralFloor,heatTransfer,hk]
  have hu : positiveFloorRegion D 0=univ := by
    ext ξ
    change (0≤weightedSpectralFloor D 0 ξ) ↔ ξ∈univ
    rw [he]
    simp
  unfold integratedSpectralFloor
  rw [hu,setIntegral_univ]
  simp [he,Q]

/-- An intrinsic certificate: only an attained time is quantified, no
auxiliary band or lower-margin parameter is needed. -/
def PicardIntegratedCertificate (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3) : Prop :=
  ∃ t : ℝ, t ∈ Ico 0 (T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀) ∧
    (Q 0 (v0S S))^2 < (integratedSpectralFloor (dadoNS ν hν S) t)^2+
        4*(4*π^2*ν)*(κ (4*π^2*ν))^2*t

theorem picard_band_implies_integrated (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (h : PicardBandCertificate ν hν S) : PicardIntegratedCertificate ν hν S := by
  obtain ⟨t,ht,B,hB,hfin,m,hm,hfloor,hbudget⟩ := h
  refine ⟨t,ht,?_⟩
  have hl := band_floor_le_integrated ht.1 hB hfin hm hfloor
  have hsq := pow_le_pow_left₀ (show 0≤m^2*(volume B).toReal by positivity) hl 2
  linarith

/-- Picard supplies the genuinely existing solution; the integrated floor
then produces the energy-window witness without any subsequent survival
assumption or arbitrary band parameters. -/
theorem picard_integrated_produces_window (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) (h : PicardIntegratedCertificate ν hν S) :
    ∃ T : ℝ, 0 < T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p) = 0) ∧
      (∀ ξ t, v (-ξ,t) = cj (v (ξ,t))) ∧
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t < T ∧
        (Q 0 (fun ξ => v (ξ,s)))^2 <
          (Q 0 (fun ξ => v (ξ,t)))^2 +
            4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s) := by
  obtain ⟨t,ht,hbudget⟩ := h
  let D := dadoNS ν hν S
  let T := T₀ D.c D.M₀
  have hD : DadoSim D := ⟨ip_v0 S hdiv,herm_v0 S⟩
  have hT := T₀_pos D.hc D.M₀
  obtain ⟨v,hv,hd,hh⟩ := ext_local hD
  refine ⟨T,hT,v,hv,hd,hh,0,t,le_rfl,ht.1,ht.2,?_⟩
  have hF := solF_of_sol hν hT hv hd hh
  have hlow := kinetic_floor_integrated hv hF (Ico_subset_Icc_self ht)
  have hlow' := pow_le_pow_left₀ (integrated_floor_nonneg D t) hlow 2
  have hinit : (fun ξ => v (ξ,0))=(v0S S : E3 → C3) := funext fun ξ => sol_zero hT.le hv ξ
  rw [hinit,sub_zero]
  linarith

theorem global_of_picard_integrated (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) (h : PicardIntegratedCertificate ν hν S) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  obtain ⟨T,hT,v,hv,hd,hh,s,t,hs,hst,ht,hbudget⟩ :=
    picard_integrated_produces_window ν hν S hdiv h
  exact global_of_energy_window ν hν S hdiv hT hv hd hh hs hst ht hbudget

/-- Remaining high data after discharging the intrinsic integrated-floor
certificate. This replaces, rather than adds to, the old band restriction. -/
def HighDataNoIntegratedFloor : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3), (∀ x, div S x = 0) →
    (S : E3 → E3) ≠ (fun _ => 0) →
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S →
    T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ <
      safeTime (4*π^2*ν) (Q 0 (v0S S)) →
    ¬ PicardIntegratedCertificate ν hν S →
    ∃ T : ℝ, 0 < T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p) = 0) ∧
      (∀ ξ t, v (-ξ,t) = cj (v (ξ,t))) ∧
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t < T ∧
        (Q 0 (fun ξ => v (ξ,s)))^2 <
          (Q 0 (fun ξ => v (ξ,t)))^2 +
            4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s)

theorem no_band_iff_no_integrated_floor : HighDataNoSpectralBand ↔ HighDataNoIntegratedFloor := by
  constructor
  · intro h ν hν S hdiv hz hsmall hp hn
    exact h ν hν S hdiv hz hsmall hp
      (fun hb => hn (picard_band_implies_integrated ν hν S hb))
  · intro h ν hν S hdiv hz hsmall hp _
    by_cases hi : PicardIntegratedCertificate ν hν S
    · exact picard_integrated_produces_window ν hν S hdiv hi
    · exact h ν hν S hdiv hz hsmall hp hi

theorem O3_iff_no_integrated_floor :
    EnstrophyAPrioriBound modeloNS ↔ HighDataNoIntegratedFloor :=
  O3_iff_no_spectral_band.trans no_band_iff_no_integrated_floor

#print axioms integrated_floor_initial
#print axioms picard_band_implies_integrated
#print axioms picard_integrated_produces_window
#print axioms global_of_picard_integrated
#print axioms no_band_iff_no_integrated_floor
#print axioms O3_iff_no_integrated_floor


/-- Nonzero frequency and positive time carry a strictly positive transfer,
distinct from the exact null at the Fourier origin. -/
theorem heatTransfer_pos {c t : ℝ} (hc : 0<c) (ht : 0<t) {ξ : E3} (hξ : ξ≠0) :
    0<heatTransfer c t ξ := by
  have hn : 0<‖ξ‖ := norm_pos_iff.mpr hξ
  unfold heatTransfer hk
  apply div_pos _ (mul_pos hc hn)
  have hp : 0<c*‖ξ‖^2*t := by positivity
  have hh : exp (-(c*‖ξ‖^2*t))<1 := exp_lt_one_iff.mpr (by linarith)
  linarith

#print axioms heatTransfer_pos
#print axioms weightedFloor_measurable
#print axioms positiveFloorRegion_measurable


/-- At nonzero frequencies approaching Fourier zero, the factor has a
positive-oriented zero limit. The exact value at zero is separately proved. -/
theorem heatTransfer_oriented_zero {c t : ℝ} (hc : 0<c) (ht : 0<t) :
    Tendsto (heatTransfer c t) (𝓝[≠] (0:E3)) (𝓝[>] (0:ℝ)) := by
  have hh : Continuous (fun ξ : E3 => ‖ξ‖*t) := continuous_norm.mul continuous_const
  have hh0 : Tendsto (fun ξ : E3 => ‖ξ‖*t) (𝓝[≠] (0:E3)) (𝓝 (0:ℝ)) := by
    have hy : Tendsto (fun ξ : E3 => ‖ξ‖*t) (𝓝[≠] (0:E3)) (𝓝 (‖(0:E3)‖*t)) :=
      (hh.tendsto (0:E3)).mono_left nhdsWithin_le_nhds
    simpa using hy
  have hz : Tendsto (heatTransfer c t) (𝓝[≠] (0:E3)) (𝓝 (0:ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh0
      (fun ξ => (heatTransfer_bounds hc ht.le ξ).1) (fun ξ => (heatTransfer_bounds hc ht.le ξ).2)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨hz,?_⟩
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact heatTransfer_pos hc ht hξ

#print axioms heatTransfer_oriented_zero


/-- The true heat-only kinetic energy is an upper bound on the guaranteed
lower floor, useful for auditing whether the criterion can apply. This is
NOT an upper bound on the nonlinear solution energy. -/
noncomputable def linearHeatEnergy (D : Dado) (t : ℝ) : ℝ :=
  ∫ ξ, (hk D.c ξ t*‖D.v₀ ξ‖)^2

theorem integrated_floor_le_heat_energy {D : Dado} {t : ℝ} (ht : 0≤t) :
    integratedSpectralFloor D t≤linearHeatEnergy D t := by
  have hi : Integrable (fun ξ => ‖D.v₀ ξ‖^2) := by
    simpa using integrable_Q (m:=4) (k:=0) (by decide) D.cont D.cota
  have hh : Continuous (fun ξ : E3 => hk D.c ξ t) := by unfold hk; fun_prop
  have hI : Integrable (fun ξ => (hk D.c ξ t*‖D.v₀ ξ‖)^2) := by
    refine hi.mono' ((hh.mul D.cont.norm).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (by positivity [hk_pos D.c ξ t])
    simpa using mul_le_mul_of_nonneg_right (hk_le_one D.hc.le ht ξ) (norm_nonneg (D.v₀ ξ))
  unfold integratedSpectralFloor linearHeatEnergy
  calc
    _ ≤ ∫ ξ in positiveFloorRegion D t, (hk D.c ξ t*‖D.v₀ ξ‖)^2 := by
      refine setIntegral_mono_on (integrated_floor_integrable ht) hI.integrableOn
        (positiveFloorRegion_measurable D t) (fun ξ hξ => ?_)
      apply pow_le_pow_left₀ (show 0≤weightedSpectralFloor D t ξ from hξ)
      unfold weightedSpectralFloor
      have hp : 0≤(2*π*Q 0 D.v₀)*heatTransfer D.c t ξ :=
        mul_nonneg (by positivity [Q_nonneg 0 D.v₀]) (heatTransfer_bounds D.hc ht ξ).1
      linarith
    _ ≤ _ := setIntegral_le_integral hI (Eventually.of_forall fun _ => sq_nonneg _)

/-- A check of nonmembership in the actual new spectral certificate,
given a kinetic-energy bound for the linear heat evolution of the datum. -/
theorem no_picard_integrated_of_heat_budget (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (h : ∀ t∈Ico 0 (T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀),
      (linearHeatEnergy (dadoNS ν hν S) t)^2+4*(4*π^2*ν)*(κ (4*π^2*ν))^2*t
        ≤ (Q 0 (v0S S))^2) :
    ¬ PicardIntegratedCertificate ν hν S := by
  rintro ⟨t,ht,hi⟩
  have hh := integrated_floor_le_heat_energy (D:=dadoNS ν hν S) ht.1
  have hsq := pow_le_pow_left₀ (integrated_floor_nonneg (dadoNS ν hν S) t) hh 2
  linarith [h t ht]

#print axioms integrated_floor_le_heat_energy
#print axioms no_picard_integrated_of_heat_budget


/-- The Picard horizon has an unconditional datum-independent upper bound.
The datum-specific time is retained, not replaced by this upper bound. -/
theorem picard_time_upper (D : Dado) : T₀ D.c D.M₀ ≤ D.c/(256*π)^2 := by
  have hR : 1≤Rad D.M₀ := by unfold Rad; linarith [le_max_right D.M₀ 0]
  have hK : 1≤Kp 4+1 := by linarith [Kp_nonneg 4]
  have hprod : 1≤(Kp 4+1)*Rad D.M₀ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hR)]
  have hden : 256*π≤256*π*(Kp 4+1)*Rad D.M₀ := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hprod
  have hpos : 0<256*π := by positivity
  have hd : δ₀ D.M₀≤1/(256*π) := by
    unfold δ₀
    exact one_div_le_one_div_of_le hpos hden
  have h := pow_le_pow_left₀ (δ₀_pos D.M₀).le hd 2
  unfold T₀
  rw [div_pow] at h
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h D.hc.le

/-- Finite-time heat-only test in exact arithmetic, independent of the
nonlinear evolution. In particular it applies to a Gaussian heat profile
once that profile is identified with the actual initial Fourier datum. -/
theorem heat_power_budget {a c ν t : ℝ} (hν : 0<ν) (ha : 0≤a) (ht : 0≤t)
    (hscale : (1+4*ν*t)^5≤2) (hmargin : 4*c*(κ c)^2≤10*ν*a) :
    a/(1+4*ν*t)^5+4*c*(κ c)^2*t≤a := by
  let x := 4*ν*t
  have hx : 0≤x := by dsimp [x]; positivity
  have hq : 0<(1+x)^5 := by positivity
  have hp : 5*x≤(1+x)^5-1 := by
    nlinarith [pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5]
  have hq2 : (1+x)^5≤2 := hscale
  have h1 : (5*x/2)*(1+x)^5≤5*x := by
    have h2 := mul_le_mul_of_nonneg_left hq2 (show 0≤5*x/2 by positivity)
    linarith
  have h2 : 5*x/2≤((1+x)^5-1)/(1+x)^5 :=
    (le_div_iff₀ hq).mpr (h1.trans hp)
  have hloss := mul_le_mul_of_nonneg_right h2 ha
  have hh : ((1+x)^5-1)/(1+x)^5*a=a-a/(1+x)^5 := by field_simp
  rw [hh] at hloss
  have hlow : (5*x/2)*a=10*ν*a*t := by dsimp [x]; ring
  rw [hlow] at hloss
  have hmargin' := mul_le_mul_of_nonneg_right hmargin ht
  change a/(1+x)^5+4*c*(κ c)^2*t≤a
  linarith

#print axioms picard_time_upper
#print axioms heat_power_budget

/-- Explicit geometric lower bound for the actual interpolation integral.
Two nested balls give I₁ ≥ 62π/51 ≥ π. -/
theorem Ione_ge_pi : π≤I₁ := by
  let B₁ := Metric.ball (0:E3) 1
  let B₂ := Metric.ball (0:E3) 2
  have hB₁ : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB₂ : MeasurableSet B₂ := Metric.isOpen_ball.measurableSet
  have hfin₁ : volume B₁ ≠ ⊤ := measure_ball_lt_top.ne
  have hfin₂ : volume B₂ ≠ ⊤ := measure_ball_lt_top.ne
  let f₁ : E3 → ℝ := B₁.indicator (fun _ => 15/34)
  let f₂ : E3 → ℝ := B₂.indicator (fun _ => 1/17)
  have hf₁ : Integrable f₁ :=
    (integrableOn_const (C:=(15/34:ℝ)) hfin₁).integrable_indicator hB₁
  have hf₂ : Integrable f₂ :=
    (integrableOn_const (C:=(1/17:ℝ)) hfin₂).integrable_indicator hB₂
  have hpt (ξ : E3) : f₁ ξ+f₂ ξ≤(1+‖ξ‖^4)⁻¹ := by
    by_cases h1 : ξ∈B₁
    · have hnorm : ‖ξ‖<1 := mem_ball_zero_iff.mp h1
      have h2 : ξ∈B₂ := mem_ball_zero_iff.mpr (by linarith)
      dsimp [f₁,f₂]
      rw [indicator_of_mem h1,indicator_of_mem h2]
      have hp := pow_le_pow_left₀ (norm_nonneg ξ) hnorm.le 4
      rw [←one_div,le_div_iff₀ (by positivity)]
      norm_num at hp ⊢
      linarith
    · by_cases h2 : ξ∈B₂
      · have hnorm : ‖ξ‖<2 := mem_ball_zero_iff.mp h2
        dsimp [f₁,f₂]
        rw [indicator_of_notMem h1,indicator_of_mem h2]
        have hp := pow_le_pow_left₀ (norm_nonneg ξ) hnorm.le 4
        rw [←one_div,le_div_iff₀ (by positivity)]
        norm_num at hp ⊢
        linarith
      · dsimp [f₁,f₂]
        rw [indicator_of_notMem h1,indicator_of_notMem h2]
        simp only [zero_add]
        positivity
  have hV₁ : (volume B₁).toReal=π*4/3 := by
    dsimp [B₁]
    rw [EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul]
    simp [ENNReal.toReal_ofReal (show 0≤π*4/3 by positivity)]
  have hV₂ : (volume B₂).toReal=8*(π*4/3) := by
    dsimp [B₂]
    rw [EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul]
    norm_num [ENNReal.toReal_ofReal (show 0≤π*4/3 by positivity)]
  have h := integral_mono (hf₁.add hf₂) integrable_w hpt
  change (∫ ξ, f₁ ξ+f₂ ξ)≤I₁ at h
  rw [integral_add hf₁ hf₂] at h
  dsimp [f₁,f₂] at h
  rw [integral_indicator hB₁,integral_indicator hB₂,setIntegral_const,setIntegral_const] at h
  change (volume B₁).toReal * (15/34)+(volume B₂).toReal*(1/17)≤I₁ at h
  rw [hV₁,hV₂] at h
  linarith [Real.pi_pos]

/-- Unconditional numeric Gaussian threshold comparison using the proved
coarse geometric bound rather than an assumed value of I₁. -/
theorem gaussian_margin_numeric_native :
    4*(4*π^2*(43/20:ℝ))*(κ (4*π^2*(43/20:ℝ)))^2 <
      10*(43/20:ℝ)*(π^3/2*(27/10:ℝ)^4) := by
  let ν : ℝ := 43/20
  let ε : ℝ := 27/10
  let c : ℝ := 4*π^2*ν
  have hν : 0<ν := by norm_num [ν]
  have hc : 0<c := by dsimp [c]; positivity
  have hπ2 : π^2≤10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have hI : 4≤I₁+1 := by linarith [Ione_ge_pi,Real.pi_gt_three]
  have hk : κ c≤(3/2:ℝ)*ν^2 := by
    unfold κ
    apply (div_le_iff₀ (by positivity [I₁_nonneg])).mpr
    have hh : 16*π^2≤(3/2:ℝ)*(337/12)*(I₁+1) := by linarith
    have hh' := mul_le_mul_of_nonneg_right hh (show 0≤π^2*ν^2 by positivity)
    dsimp [c]
    convert hh' using 1 <;> ring
  have hk2 := pow_le_pow_left₀ (κ_pos hc).le hk 2
  have hnum : (κ c)^2 < (5/16:ℝ)*π*ε^4 := by
    have hπ := Real.pi_gt_three
    have hnum : ((3/2:ℝ)*ν^2)^2 < (5/16:ℝ)*π*ε^4 := by
      dsimp [ν,ε]
      nlinarith
    exact hk2.trans_lt hnum
  have hmul := mul_lt_mul_of_pos_left hnum (show 0<4*c by positivity)
  change 4*c*(κ c)^2 < 10*ν*(π^3/2*ε^4)
  convert hmul using 1 <;> dsimp [c] <;> ring

#print axioms Ione_ge_pi
#print axioms gaussian_margin_numeric_native


/-- Exact audit against the full current spectral certificate for the
candidate Gaussian. The only unproved analytic premises here are the
identities connecting the genuine Fourier datum to its Gaussian moments
and heat profile. No regularity or spectral-certificate failure is assumed. -/
theorem gaussian_formula_excludes_current_cover (S : SchwartzMap E3 E3)
    (hν : 0 < (43/20:ℝ))
    (hA : (Q 0 (v0S S))^2=π^3/2*(27/10:ℝ)^4)
    (hAE : Q 0 (v0S S)*Q 1 (v0S S)=5*π/8*(27/10:ℝ)^4)
    (hheat : ∀ t≥0, (linearHeatEnergy (dadoNS (43/20) hν S) t)^2=
       (π^3/2*(27/10:ℝ)^4)/(1+4*(43/20:ℝ)*t)^5) :
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData (43/20) S ∧
    T₀ (dadoNS (43/20) hν S).c (dadoNS (43/20) hν S).M₀ <
      safeTime (4*π^2*(43/20:ℝ)) (Q 0 (v0S S)) ∧
    ¬ PicardIntegratedCertificate (43/20) hν S := by
  let ν : ℝ := 43/20
  let ε : ℝ := 27/10
  let c : ℝ := 4*π^2*ν
  let a : ℝ := π^3/2*ε^4
  let D := dadoNS ν hν S
  let T := T₀ D.c D.M₀
  have hc : 0<c := by dsimp [c]; positivity
  have ha : 0<a := by dsimp [a,ε]; positivity
  have hT : 0<T := T₀_pos D.hc D.M₀
  have hA' : Q 0 (v0S S)^2=a := hA
  have hmargin : 4*c*(κ c)^2<10*ν*a := gaussian_margin_numeric_native
  have hTc : T≤ν/16384 := by
    have h := picard_time_upper D
    change T≤c/(256*π)^2 at h
    have he : c/(256*π)^2=ν/16384 := by dsimp [c]; field_simp [Real.pi_ne_zero]; ring
    rwa [he] at h
  have hbudget (t : ℝ) (ht : 0≤t) (htT : t≤T) :
      a/(1+4*ν*t)^5+4*c*(κ c)^2*t≤a := by
    have hsmall : 1+4*ν*t≤(101/100:ℝ) := by
      have h := htT.trans hTc
      dsimp [ν] at h ⊢
      linarith
    have hscale : (1+4*ν*t)^5≤2 :=
      (pow_le_pow_left₀ (by positivity) hsmall 5).trans (by norm_num)
    exact heat_power_budget hν ha.le ht hscale hmargin.le
  have hqpos : 0<a/(1+4*ν*T)^5 := by positivity
  have hTsafe : T<safeTime c (Q 0 (v0S S)) := by
    unfold safeTime
    apply (lt_div_iff₀ (by positivity [κ_pos hc])).mpr
    rw [hA']
    linarith [hbudget T hT.le le_rfl]
  have hNo : ¬ PicardIntegratedCertificate ν hν S := by
    apply no_picard_integrated_of_heat_budget ν hν S
    intro t ht
    change (linearHeatEnergy D t)^2+4*c*(κ c)^2*t≤Q 0 (v0S S)^2
    rw [hheat t ht.1,hA']
    exact hbudget t ht.1 ht.2.le
  have hκsmall : (κ c)^2 < 5*π/16*ε^4 := by
    have he : 4*c*(5*π/16*ε^4)=10*ν*a := by dsimp [a,c]; ring
    rw [←he] at hmargin
    exact (mul_lt_mul_iff_of_pos_left (show 0<4*c by positivity)).mp hmargin
  have hAEbig : (κ c)^2 < Q 0 (v0S S)*Q 1 (v0S S) := by
    rw [hAE]
    change (κ c)^2 < 5*π/8*ε^4
    have hp : 0<5*π/16*ε^4 := by dsimp [ε]; positivity
    linarith
  have hNotSmall : ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S := by
    intro hs
    obtain ⟨A,E,r,hApos,hEpos,hr,hQA,hQE,hscale,hsmall⟩ := hs
    have hprod : Q 0 (v0S S)*Q 1 (v0S S)≤(r*E)^2 := by
      calc
        _ ≤ A*E := mul_le_mul hQA hQE (Q_nonneg 1 _) hApos.le
        _ ≤ (r^2*E)*E := mul_le_mul_of_nonneg_right hscale hEpos.le
        _ = _ := by ring
    have hlt : r*E<κ c := by
      unfold κ
      apply (lt_div_iff₀ (by positivity [I₁_nonneg])).mpr
      change r*E*((337/12:ℝ)*π^2*(I₁+1))<c^2
      have hh : (337/12:ℝ)*π^2*(I₁+1)≤32*π^2*(I₁+1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg π)) (by positivity [I₁_nonneg])
      have hh' := mul_le_mul_of_nonneg_left hh (show 0≤r*E by positivity)
      change 32*π^2*(I₁+1)*r*E<c^2 at hsmall
      exact lt_of_le_of_lt hh' (by convert hsmall using 1 <;> ring)
    have hsquare : (r*E)^2 < (κ c)^2 := by
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0<κ c+r*E by positivity [κ_pos hc])]
    exact (not_lt_of_ge (hprod.trans hsquare.le)) hAEbig
  exact ⟨hNotSmall,hTsafe,hNo⟩

#print axioms gaussian_formula_excludes_current_cover


/-- Arithmetic component of the critical Sobolev test for the candidate
Gaussian, using the cycles-per-unit Fourier convention of this kernel.
The Gaussian transform and the fractional Sobolev estimate themselves
are separate analytic obligations. -/
theorem gaussian_critical_numeric :
    (4/3:ℝ)*(27/10)^2 < π*(43/20)^2 := by
  nlinarith [Real.pi_gt_three]

#print axioms gaussian_critical_numeric

end ATK.NSSpectralEnergyWindow
