import ATK.NSEnergySafeEntry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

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


/-! ## Direct Gaussian moments and exact integral spectral deficit -/


noncomputable def gaussianWeight (b : ℝ) (k : ℕ) (ξ : E3) : ℝ :=
  ‖ξ‖^k * exp (-b*‖ξ‖^2)

theorem radial_moment_integrable {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (gaussianWeight b k) := by
  unfold gaussianWeight
  rw [integrable_fun_norm_addHaar volume (f:=fun r : ℝ => r^k*exp (-b*r^2))]
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hdim]
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(k:ℝ)+2) (p:=2) (b:=b) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num) hb
  apply hi.congr_fun _ measurableSet_Ioi
  intro r hr
  change r^((k:ℝ)+2)*exp (-b*r^(2:ℝ)) = r^2*(r^k*exp (-b*r^2))
  rw [show (k:ℝ)+2 = ((k+2:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast, show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_add]
  ring

theorem radial_moment_integral {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (∫ ξ : E3, gaussianWeight b k ξ) =
     4*π * (b ^ (-((k:ℝ)+3)/2) * (1/2) * Gamma (((k:ℝ)+3)/2)) := by
  unfold gaussianWeight
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => r^k*exp (-b*r^2))]
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hdim,measureReal_def,EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0≤π*4/3),smul_eq_mul]
  have h : (∫ r in Ioi (0:ℝ), r^2*(r^k*exp (-b*r^2))) =
     (∫ r in Ioi (0:ℝ), r^((k:ℝ)+2)*exp (-b*r^(2:ℝ))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change r^2*(r^k*exp (-b*r^2)) = r^((k:ℝ)+2)*exp (-b*r^(2:ℝ))
    rw [show (k:ℝ)+2 = ((k+2:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast, show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_add]
    ring
  simp only [neg_mul] at h
  rw [h]
  have hG := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(k:ℝ)+2) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) hb
  have hG' : (∫ r in Ioi (0:ℝ), r^((k:ℝ)+2)*exp (-(b*r^(2:ℝ)))) = b^(-((k:ℝ)+2+1)/2)*(1/2)*Gamma (((k:ℝ)+2+1)/2) := by
    simpa only [neg_mul] using hG
  calc
    _ = 3*(π*4/3*(b^(-((k:ℝ)+2+1)/2)*(1/2)*Gamma (((k:ℝ)+2+1)/2))) :=
      congrArg (fun x : ℝ => 3*(π*4/3*x)) hG'
    _ = _ := by
      have he : -((k:ℝ)+2+1)/2 = (-3 + -(k:ℝ))/2 := by ring
      have hg : ((k:ℝ)+2+1)/2 = ((k:ℝ)+3)/2 := by ring
      rw [he,hg]
      ring

theorem coord_gaussian_integrable {b : ℝ} (hb : 0<b) (k : ℕ) (i : Fin 3) :
    Integrable (fun ξ : E3 => (ξ.ofLp i)^2 * gaussianWeight b k ξ) := by
  have hc : Continuous (fun ξ : E3 => (ξ.ofLp i)^2 * gaussianWeight b k ξ) := by unfold gaussianWeight; fun_prop
  apply (radial_moment_integrable hb (k+2)).mono' hc.aestronglyMeasurable
  filter_upwards [] with ξ
  have hnorm : (ξ.ofLp i)^2 ≤ ‖ξ‖^2 := by
    have hh := EuclideanSpace.norm_sq_eq ξ
    have h := Finset.single_le_sum (f:=fun j : Fin 3 => ‖ξ.ofLp j‖^2) (fun j hj => sq_nonneg _) (Finset.mem_univ i)
    rw [←hh, Real.norm_eq_abs, sq_abs] at h
    exact h
  rw [Real.norm_of_nonneg (by unfold gaussianWeight; positivity)]
  unfold gaussianWeight
  calc
    _ ≤ ‖ξ‖^2*(‖ξ‖^k*exp (-b*‖ξ‖^2)) := mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem coord_gaussian_equal (b : ℝ) (k : ℕ) (i j : Fin 3) :
    (∫ ξ : E3, (ξ.ofLp i)^2 * gaussianWeight b k ξ) =
    (∫ ξ : E3, (ξ.ofLp j)^2 * gaussianWeight b k ξ) := by
  let e : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have h := e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
      (fun ξ : E3 => (ξ.ofLp j)^2 * gaussianWeight b k ξ)
  have he (ξ : E3) : (e ξ).ofLp j = ξ.ofLp i := by
    change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) ξ).ofLp j = _
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    simp [Equiv.piCongrLeft']
  simpa only [he,gaussianWeight,e.norm_map] using h

theorem gaussian_angular_moment {b : ℝ} (hb : 0<b) (k : ℕ) :
    (∫ ξ : E3, ((ξ.ofLp 0)^2+(ξ.ofLp 1)^2)*gaussianWeight b k ξ) =
      (2/3:ℝ)*(∫ ξ : E3, gaussianWeight b (k+2) ξ) := by
  let F (i : Fin 3) (ξ : E3) := (ξ.ofLp i)^2 * gaussianWeight b k ξ
  have hI (i : Fin 3) : Integrable (F i) := coord_gaussian_integrable hb k i
  have hsum : (∫ ξ : E3, gaussianWeight b (k+2) ξ) =
      (∫ ξ, F 0 ξ)+(∫ ξ,F 1 ξ)+(∫ ξ,F 2 ξ) := by
    rw [←integral_add (hI 0) (hI 1)]
    change (∫ ξ : E3, gaussianWeight b (k+2) ξ) = (∫ ξ, (F 0+F 1) ξ)+(∫ ξ, F 2 ξ)
    rw [←integral_add ((hI 0).add (hI 1)) (hI 2)]
    apply integral_congr_ae
    filter_upwards [] with ξ
    change gaussianWeight b (k+2) ξ = F 0 ξ+F 1 ξ+F 2 ξ
    have hh := EuclideanSpace.norm_sq_eq ξ
    rw [Fin.sum_univ_three] at hh
    simp only [Real.norm_eq_abs, sq_abs] at hh
    unfold F gaussianWeight
    rw [pow_add, mul_comm (‖ξ‖^k) (‖ξ‖^2),hh]
    ring
  have ha : (∫ ξ : E3, ((ξ.ofLp 0)^2+(ξ.ofLp 1)^2)*gaussianWeight b k ξ) =
    (∫ ξ,F 0 ξ)+(∫ ξ,F 1 ξ) := by
    rw [←integral_add (hI 0) (hI 1)]
    apply integral_congr_ae
    filter_upwards [] with ξ
    unfold F
    ring
  have h01 := coord_gaussian_equal b k 0 1
  have h02 := coord_gaussian_equal b k 0 2
  change (∫ ξ,F 0 ξ)=(∫ ξ,F 1 ξ) at h01
  change (∫ ξ,F 0 ξ)=(∫ ξ,F 2 ξ) at h02
  linarith

#print axioms radial_moment_integrable
#print axioms radial_moment_integral
#print axioms coord_gaussian_equal
#print axioms gaussian_angular_moment
/-- Actual Fourier density of the Gaussian swirl, with the parameter b
kept separate so heat dilation is expressed without discarding its scale. -/
noncomputable def gaussianDensity (ε b : ℝ) (ξ : E3) : ℝ :=
  4*π^5*ε^2*((ξ.ofLp 0)^2+(ξ.ofLp 1)^2)*exp (-b*‖ξ‖^2)

noncomputable def gaussianMoment (ε b : ℝ) (k : ℕ) : ℝ :=
  ∫ ξ : E3, ‖ξ‖^k * gaussianDensity ε b ξ

theorem gaussianDensity_nonneg (ε b : ℝ) (ξ : E3) : 0 ≤ gaussianDensity ε b ξ := by
  unfold gaussianDensity; positivity

theorem gaussianDensity_continuous (ε b : ℝ) : Continuous (gaussianDensity ε b) := by
  unfold gaussianDensity; fun_prop

theorem gaussianMoment_integrable (ε : ℝ) {b : ℝ} (hb : 0<b) (k : ℕ) :
    Integrable (fun ξ : E3 => ‖ξ‖^k * gaussianDensity ε b ξ) := by
  have h0 := coord_gaussian_integrable hb k 0
  have h1 := coord_gaussian_integrable hb k 1
  have h := (h0.add h1).const_mul (4*π^5*ε^2)
  apply h.congr
  filter_upwards [] with ξ
  change 4*π^5*ε^2*((ξ.ofLp 0)^2*gaussianWeight b k ξ+(ξ.ofLp 1)^2*gaussianWeight b k ξ) = _
  unfold gaussianDensity gaussianWeight
  ring

theorem gaussianMoment_formula (ε : ℝ) {b : ℝ} (hb : 0<b) (k : ℕ) :
    gaussianMoment ε b k =
      (16*π^6*ε^2/3) * b^(-((k:ℝ)+5)/2) * Gamma (((k:ℝ)+5)/2) := by
  unfold gaussianMoment
  calc
    _ = ∫ ξ : E3, (4*π^5*ε^2)*(((ξ.ofLp 0)^2+(ξ.ofLp 1)^2)*gaussianWeight b k ξ) := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      unfold gaussianDensity gaussianWeight
      ring
    _ = _ := by
      rw [integral_const_mul,gaussian_angular_moment hb,radial_moment_integral hb]
      push_cast
      ring

theorem gamma_five_half_exact : Gamma (5/2) = 3*sqrt π/4 := by
  have h1 := Real.Gamma_add_one (s:=(1/2:ℝ)) (by norm_num)
  have h2 := Real.Gamma_add_one (s:=(3/2:ℝ)) (by norm_num)
  rw [Real.Gamma_one_half_eq] at h1
  norm_num at h1 h2 ⊢
  rw [h2, h1]
  ring

theorem gamma_seven_half_exact : Gamma (7/2) = 15*sqrt π/8 := by
  have hh := Real.Gamma_add_one (s:=(5/2:ℝ)) (by norm_num)
  rw [gamma_five_half_exact] at hh
  norm_num at hh ⊢
  rw [hh]; ring

theorem gaussianMoment_zero (ε : ℝ) {b : ℝ} (hb : 0<b) :
    gaussianMoment ε b 0 = 4*π^6*ε^2*b^(-(5/2:ℝ))*sqrt π := by
  rw [gaussianMoment_formula ε hb]
  norm_num [gamma_five_half_exact]
  ring

theorem gaussianMoment_one (ε : ℝ) {b : ℝ} (hb : 0<b) :
    gaussianMoment ε b 1 = (32*π^6*ε^2/3)/b^3 := by
  rw [gaussianMoment_formula ε hb]
  norm_num
  ring

theorem gaussianMoment_two (ε : ℝ) {b : ℝ} (hb : 0<b) :
    gaussianMoment ε b 2 = (5/(2*b))*gaussianMoment ε b 0 := by
  rw [gaussianMoment_formula ε hb,gaussianMoment_zero ε hb]
  norm_num [gamma_seven_half_exact]
  have h : b^(-(7/2:ℝ)) = b^(-(5/2:ℝ))*b⁻¹ := by
    rw [show (-(7/2:ℝ)) = -(5/2:ℝ)+(-1) by norm_num, Real.rpow_add hb, Real.rpow_neg_one]
  rw [h]
  ring

#print axioms gaussianMoment_integrable
#print axioms gaussianMoment_formula
#print axioms gaussianMoment_zero
#print axioms gaussianMoment_one
#print axioms gaussianMoment_two
theorem gaussianMoment_zero_sq (ε : ℝ) {b : ℝ} (hb : 0<b) :
    (gaussianMoment ε b 0)^2 = 16*π^13*ε^4/b^5 := by
  rw [gaussianMoment_zero ε hb]
  have hpow : (b^(-(5/2:ℝ)))^2 = (b^5)⁻¹ := by
    rw [pow_two, ← Real.rpow_add hb, show -(5/2:ℝ)+ -(5/2:ℝ) = -(↑(5:ℕ):ℝ) by norm_num,
      Real.rpow_neg hb.le,Real.rpow_natCast]
  calc
    _ = 16*π^12*ε^4*(b^(-(5/2:ℝ)))^2*(sqrt π)^2 := by ring
    _ = _ := by rw [hpow, Real.sq_sqrt Real.pi_nonneg]; ring

theorem gaussianMoment_initial_sq (ε : ℝ) :
    (gaussianMoment ε (2*π^2) 0)^2 = π^3*ε^4/2 := by
  rw [gaussianMoment_zero_sq ε (by positivity)]
  field_simp [Real.pi_ne_zero]
  ring

theorem gaussianMoment_initial_critical (ε : ℝ) :
    gaussianMoment ε (2*π^2) 1 = 4/3*ε^2 := by
  rw [gaussianMoment_one ε (by positivity)]
  field_simp [Real.pi_ne_zero]
  ring

theorem gaussianMoment_initial_AE (ε : ℝ) :
    gaussianMoment ε (2*π^2) 0 * gaussianMoment ε (2*π^2) 2 = 5*π*ε^4/8 := by
  rw [gaussianMoment_two ε (by positivity)]
  calc
    _ = (5/(2*(2*π^2)))*(gaussianMoment ε (2*π^2) 0)^2 := by ring
    _ = _ := by rw [gaussianMoment_initial_sq]; field_simp [Real.pi_ne_zero]; ring

theorem gaussianMoment_heat_sq (ε ν t : ℝ) (hν : 0<ν) (ht : 0≤t) :
    (gaussianMoment ε (2*π^2+2*(4*π^2*ν)*t) 0)^2 =
      (π^3*ε^4/2)/(1+4*ν*t)^5 := by
  have hb : 0 < 2*π^2+2*(4*π^2*ν)*t := by positivity
  rw [gaussianMoment_zero_sq ε hb]
  have h1 : 0 < 1+4*ν*t := by positivity
  field_simp [Real.pi_ne_zero, hb.ne', h1.ne']
  ring

#print axioms gaussianMoment_zero_sq
#print axioms gaussianMoment_initial_sq
#print axioms gaussianMoment_initial_critical
#print axioms gaussianMoment_initial_AE
#print axioms gaussianMoment_heat_sq

open scoped SchwartzMap
open ATK.NSEnergia ATK.NSEquacao ATK.NSPicard ATK.NSEnergySafeEntry
theorem gaussian_profile_Q (S : SchwartzMap E3 E3) (ε : ℝ)
    (hprofile : ∀ ξ : E3, ‖v0S S ξ‖^2 = gaussianDensity ε (2*π^2) ξ) (k : ℕ) :
    Q k (v0S S) = gaussianMoment ε (2*π^2) (2*k) := by
  unfold Q gaussianMoment
  simp_rw [hprofile]

theorem gaussian_profile_heat (S : SchwartzMap E3 E3) (ε ν : ℝ) (hν : 0<ν)
    (hprofile : ∀ ξ : E3, ‖v0S S ξ‖^2 = gaussianDensity ε (2*π^2) ξ) (t : ℝ) :
    linearHeatEnergy (dadoNS ν hν S) t = gaussianMoment ε (2*π^2+2*(4*π^2*ν)*t) 0 := by
  unfold linearHeatEnergy gaussianMoment
  apply integral_congr_ae
  filter_upwards [] with ξ
  change (hk (4*π^2*ν) ξ t*‖v0S S ξ‖)^2 = _
  rw [mul_pow,hprofile]
  unfold hk gaussianDensity
  rw [← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat, pow_zero, one_mul]
  rw [←mul_assoc, mul_comm (exp _) _, mul_assoc]
  -- combine the two exponentials in the product
  calc
    _ = (4*π^5*ε^2*((ξ.ofLp 0)^2+(ξ.ofLp 1)^2)) *
      (exp (2 * -(4*π^2*ν*‖ξ‖^2*t)) * exp (-(2*π^2)*‖ξ‖^2)) := by ring
    _ = _ := by rw [←Real.exp_add]; congr 1; congr 1; ring

/-- The three previously independent moment/heat premises are produced by
one pointwise Fourier-density identity; the original consumer is reused. -/
theorem gaussian_profile_excludes_current_cover (S : SchwartzMap E3 E3)
    (hν : 0 < (43/20:ℝ))
    (hprofile : ∀ ξ : E3, ‖v0S S ξ‖^2 = gaussianDensity (27/10) (2*π^2) ξ) :
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData (43/20) S ∧
    T₀ (dadoNS (43/20) hν S).c (dadoNS (43/20) hν S).M₀ <
      safeTime (4*π^2*(43/20:ℝ)) (Q 0 (v0S S)) ∧
    ¬ PicardIntegratedCertificate (43/20) hν S := by
  apply gaussian_formula_excludes_current_cover S hν
  · rw [gaussian_profile_Q S _ hprofile 0]
    norm_num [gaussianMoment_initial_sq]
    ring
  · rw [gaussian_profile_Q S _ hprofile 0, gaussian_profile_Q S _ hprofile 1]
    norm_num [gaussianMoment_initial_AE]
    ring
  · intro t ht
    rw [gaussian_profile_heat S _ _ hν hprofile,gaussianMoment_heat_sq _ _ _ hν ht]
    ring

#print axioms gaussian_profile_Q
#print axioms gaussian_profile_heat
#print axioms gaussian_profile_excludes_current_cover
/-! ### Direct integral deficit: two energy regions, no truncated moments. -/

def lowEnergyRegion (f : E3 → ℝ) (a : ℝ) : Set E3 := {ξ | f ξ ≤ a}
def highEnergyRegion (f : E3 → ℝ) (a : ℝ) : Set E3 := {ξ | 2*a ≤ f ξ}
noncomputable def energyL (f : E3 → ℝ) (a : ℝ) : ℝ := ∫ ξ in lowEnergyRegion f a, f ξ
noncomputable def energyH (f : E3 → ℝ) (a : ℝ) : ℝ := ∫ ξ in highEnergyRegion f a, f ξ
noncomputable def deficitMin (f : E3 → ℝ) (a : ℝ) : ℝ := min (energyL f a) (energyH f a / 2)
noncomputable def eta_frac (f : E3 → ℝ) (a : ℝ) : ℝ := deficitMin f a / (∫ ξ, f ξ)
noncomputable def Hstar (f : E3 → ℝ) : ℝ :=
  ⨆ q : {q : ℝ // 0 < q}, q.val * (volume {ξ : E3 | q.val ≤ f ξ}).toReal

theorem lowEnergyRegion_measurable {f : E3 → ℝ} (hf : Measurable f) (a : ℝ) :
    MeasurableSet (lowEnergyRegion f a) := measurableSet_le hf measurable_const

theorem highEnergyRegion_measurable {f : E3 → ℝ} (hf : Measurable f) (a : ℝ) :
    MeasurableSet (highEnergyRegion f a) := measurableSet_le measurable_const hf

theorem superlevel_finite {f : E3 → ℝ} (hf : Measurable f) (hi : Integrable f)
    {q : ℝ} (hq : 0 < q) :
    volume {ξ : E3 | q ≤ f ξ} < ⊤ := by
  let B : Set E3 := {ξ | q ≤ f ξ}
  have hm : MeasurableSet B := measurableSet_le measurable_const hf
  have hconst : IntegrableOn (fun _ : E3 => q) B := by
    apply hi.integrableOn.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem hm] with ξ hξ
    rw [Real.norm_of_nonneg hq.le]
    exact hξ
  rcases (integrableOn_const_iff (by finiteness : ‖q‖ₑ ≠ ⊤)).mp hconst with hz | hv
  · exfalso
    exact hq.ne' (by simpa using hz)
  · exact hv

theorem spectral_deficit_band {f : E3 → ℝ} (hf : Measurable f) (hi : Integrable f)
    (hn : ∀ ξ, 0 ≤ f ξ) (a q : ℝ) (hq : 0 < q) :
    q * (volume {ξ : E3 | q ≤ f ξ}).toReal ≤ (∫ ξ, f ξ) - deficitMin f a := by
  let B : Set E3 := {ξ | q ≤ f ξ}
  let L := lowEnergyRegion f a
  let H := highEnergyRegion f a
  have hb : MeasurableSet B := measurableSet_le measurable_const hf
  have hl : MeasurableSet L := lowEnergyRegion_measurable hf a
  have hh : MeasurableSet H := highEnergyRegion_measurable hf a
  have hfin := (superlevel_finite hf hi hq).ne
  have hic : Integrable (B.indicator (fun _ => q)) := by
    rw [integrable_indicator_iff hb]
    exact integrableOn_const hfin
  have hI : (∫ ξ, B.indicator (fun _ => q) ξ) = q*(volume B).toReal := by
    rw [integral_indicator hb, setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
  by_cases hqa : a < q
  · have hineq : ∀ ξ, B.indicator (fun _ => q) ξ + L.indicator f ξ ≤ f ξ := by
      intro ξ
      by_cases hξ : ξ ∈ B
      · have hnL : ξ ∉ L := fun h => (not_lt_of_ge (show f ξ ≤ a from h)) (hqa.trans_le (show q ≤ f ξ from hξ))
        simp [Set.indicator_of_mem hξ, Set.indicator_of_notMem hnL, show q ≤ f ξ from hξ]
      · rw [Set.indicator_of_notMem hξ, zero_add]
        by_cases hξL : ξ ∈ L
        · rw [Set.indicator_of_mem hξL]
        · rw [Set.indicator_of_notMem hξL]; exact hn ξ
    have h := integral_mono (hic.add (hi.indicator hl)) hi hineq
    change (∫ ξ, B.indicator (fun _ => q) ξ + L.indicator f ξ) ≤ ∫ ξ, f ξ at h
    rw [integral_add hic (hi.indicator hl), hI, integral_indicator hl] at h
    have hm : deficitMin f a ≤ energyL f a := min_le_left _ _
    change q*(volume B).toReal + energyL f a ≤ ∫ ξ, f ξ at h
    change q*(volume B).toReal ≤ (∫ ξ, f ξ) - deficitMin f a
    linarith
  · have hqa' : q ≤ a := le_of_not_gt hqa
    have hhalf : Integrable (fun ξ => H.indicator f ξ / 2) := (hi.indicator hh).div_const 2
    have hineq : ∀ ξ, B.indicator (fun _ => q) ξ + H.indicator f ξ / 2 ≤ f ξ := by
      intro ξ
      by_cases hξ : ξ ∈ B <;> by_cases hξH : ξ ∈ H
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξH]
        have hhigh : 2*a ≤ f ξ := hξH
        linarith
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_notMem hξH]
        simpa using (show q ≤ f ξ from hξ)
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_mem hξH]
        linarith [hn ξ]
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξH]
        simpa using hn ξ
    have h := integral_mono (hic.add hhalf) hi hineq
    change (∫ ξ, B.indicator (fun _ => q) ξ + H.indicator f ξ/2) ≤ ∫ ξ, f ξ at h
    rw [integral_add hic hhalf, hI, integral_div, integral_indicator hh] at h
    have hm : deficitMin f a ≤ energyH f a / 2 := min_le_right _ _
    change q*(volume B).toReal + energyH f a/2 ≤ ∫ ξ, f ξ at h
    change q*(volume B).toReal ≤ (∫ ξ, f ξ) - deficitMin f a
    linarith

theorem spectral_deficit_lemma {f : E3 → ℝ} (hf : Measurable f) (hi : Integrable f)
    (hn : ∀ ξ, 0 ≤ f ξ) (a : ℝ) :
    Hstar f ≤ (∫ ξ, f ξ) - deficitMin f a := by
  let _ : Nonempty {q : ℝ // 0 < q} := ⟨⟨1, by norm_num⟩⟩
  exact ciSup_le fun q => spectral_deficit_band hf hi hn a q.val q.property

theorem deficitMin_ge (f : E3 → ℝ) (a : ℝ)
    (hL : (∫ ξ, f ξ) / 100 ≤ energyL f a)
    (hH : (∫ ξ, f ξ) / 50 ≤ energyH f a) :
    (∫ ξ, f ξ) / 100 ≤ deficitMin f a := by
  unfold deficitMin
  exact le_min hL (by linarith)

theorem Hstar_le_rational {f : E3 → ℝ} (hf : Measurable f) (hi : Integrable f)
    (hn : ∀ ξ, 0 ≤ f ξ) (a : ℝ)
    (hL : (∫ ξ, f ξ)/100 ≤ energyL f a)
    (hH : (∫ ξ, f ξ)/50 ≤ energyH f a) :
    Hstar f ≤ (99/100:ℝ)*(∫ ξ, f ξ) := by
  linarith [deficitMin_ge f a hL hH, spectral_deficit_lemma hf hi hn a]

#print axioms spectral_deficit_band
#print axioms spectral_deficit_lemma
#print axioms Hstar_le_rational



def radialShell (l r : ℝ) : Set E3 := Metric.ball 0 r \ Metric.ball 0 l

theorem radialShell_mem (l r : ℝ) (ξ : E3) :
    ξ ∈ radialShell l r ↔ l ≤ ‖ξ‖ ∧ ‖ξ‖ < r := by
  simp [radialShell, Metric.mem_ball, dist_zero_right, and_comm]

theorem radialShell_measurable (l r : ℝ) : MeasurableSet (radialShell l r) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet

theorem radialShell_volume (l r : ℝ) (hl : 0≤l) (hlr : l≤r) :
    (volume (radialShell l r)).toReal = (4*π/3)*(r^3-l^3) := by
  have hco : Metric.ball (0:E3) l ⊆ Metric.ball 0 r := Metric.ball_subset_ball hlr
  have hfin (x : ℝ) : volume (Metric.ball (0:E3) x) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]; finiteness
  rw [radialShell,measure_sdiff hco Metric.isOpen_ball.measurableSet.nullMeasurableSet (hfin l)]
  rw [ENNReal.toReal_sub_of_le (measure_mono hco) (hfin r)]
  rw [EuclideanSpace.volume_ball_fin_three,EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl, ENNReal.toReal_ofReal (hl.trans hlr),
    ENNReal.toReal_ofReal (by positivity : 0≤π*4/3)]
  ring

theorem coord_gaussian_shell_equal (b l r : ℝ) (i j : Fin 3) :
    (∫ ξ in radialShell l r, (ξ.ofLp i)^2 * gaussianWeight b 0 ξ) =
    (∫ ξ in radialShell l r, (ξ.ofLp j)^2 * gaussianWeight b 0 ξ) := by
  let e : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  let S := radialShell l r
  have hm := radialShell_measurable l r
  rw [←integral_indicator hm,←integral_indicator hm]
  have h := e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
      (S.indicator (fun ξ : E3 => (ξ.ofLp j)^2 * gaussianWeight b 0 ξ))
  have he (ξ : E3) : (e ξ).ofLp j = ξ.ofLp i := by
    change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) ξ).ofLp j = _
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    simp [Equiv.piCongrLeft']
  have heS (ξ : E3) : e ξ ∈ S ↔ ξ ∈ S := by
    simp only [S,radialShell_mem,e.norm_map]
  convert h using 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  by_cases hx : ξ ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((heS ξ).mpr hx),he]
    simp [gaussianWeight,e.norm_map]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (fun h => hx ((heS ξ).mp h))]

theorem gaussian_shell_angular (ε : ℝ) {b : ℝ} (hb : 0<b) (l r : ℝ) :
    (∫ ξ in radialShell l r, gaussianDensity ε b ξ) =
      (4*π^5*ε^2)*(2/3:ℝ)*(∫ ξ in radialShell l r, gaussianWeight b 2 ξ) := by
  let S := radialShell l r
  let F (i : Fin 3) (ξ : E3) := (ξ.ofLp i)^2 * gaussianWeight b 0 ξ
  have hI (i : Fin 3) : IntegrableOn (F i) S := (coord_gaussian_integrable hb 0 i).integrableOn
  have hsum : (∫ ξ in S, gaussianWeight b 2 ξ) =
      (∫ ξ in S, F 0 ξ)+(∫ ξ in S,F 1 ξ)+(∫ ξ in S,F 2 ξ) := by
    rw [←integral_add (hI 0) (hI 1)]
    change (∫ ξ in S, gaussianWeight b 2 ξ) = (∫ ξ in S, (F 0+F 1) ξ)+(∫ ξ in S, F 2 ξ)
    rw [←integral_add ((hI 0).add (hI 1)) (hI 2)]
    apply integral_congr_ae
    filter_upwards [] with ξ
    change gaussianWeight b 2 ξ = F 0 ξ+F 1 ξ+F 2 ξ
    have hh := EuclideanSpace.norm_sq_eq ξ
    rw [Fin.sum_univ_three] at hh
    simp only [Real.norm_eq_abs, sq_abs] at hh
    unfold F gaussianWeight
    rw [hh]
    ring
  have h01 := coord_gaussian_shell_equal b l r 0 1
  have h02 := coord_gaussian_shell_equal b l r 0 2
  change (∫ ξ in S,F 0 ξ)=(∫ ξ in S,F 1 ξ) at h01
  change (∫ ξ in S,F 0 ξ)=(∫ ξ in S,F 2 ξ) at h02
  have ha : (∫ ξ in S, gaussianDensity ε b ξ) =
      (4*π^5*ε^2)*((∫ ξ in S,F 0 ξ)+(∫ ξ in S,F 1 ξ)) := by
    rw [←integral_add (hI 0) (hI 1),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with ξ
    unfold gaussianDensity F gaussianWeight
    ring
  change (∫ ξ in S,gaussianDensity ε b ξ) = _
  rw [ha]
  have hlin : (∫ ξ in S,F 0 ξ)+(∫ ξ in S,F 1 ξ) = (2/3:ℝ)*(∫ ξ in S, gaussianWeight b 2 ξ) := by
    linarith
  rw [hlin]
  ring

theorem xExp_antitone : AntitoneOn (fun x : ℝ => x*exp (-x)) (Ici 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 1) (by fun_prop) (by fun_prop)
  intro x hx
  have hx1 : 1 ≤ x := (interior_subset hx)
  have hd : HasDerivAt (fun x : ℝ => x*exp (-x)) (exp (-x)-x*exp (-x)) x := by
    convert (hasDerivAt_id x).mul ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg) using 1
    · rfl
    · simp; ring
  rw [hd.deriv]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (Real.exp_pos (-x)).le]

theorem exp_four_bound : (4:ℝ)*exp (-4) ≤ 1/12 := by
  have he : (8/3:ℝ)<exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/3) he.le 4
  rw [←Real.exp_nat_mul] at hp
  norm_num at hp
  rw [Real.exp_neg]
  rw [←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos 4)).mpr
  linarith


theorem exp_six_bound : (1/433:ℝ) ≤ exp (-6) := by
  have he : exp 1 < (11/4:ℝ) := by linarith [Real.exp_one_lt_d9]
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 6
  rw [←Real.exp_nat_mul] at hp
  norm_num at hp
  rw [Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos 6) (by linarith)

theorem exp_three_half_bound : (4/19:ℝ) ≤ exp (-(3/2:ℝ)) := by
  have he : exp 1 < (11/4:ℝ) := by linarith [Real.exp_one_lt_d9]
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
  rw [←Real.exp_nat_mul] at hp
  norm_num at hp
  have hsq : (exp (3/2:ℝ))^2 = exp 3 := by
    rw [←Real.exp_nat_mul]; norm_num
  have hu : exp (3/2:ℝ) ≤ 19/4 := by nlinarith [Real.exp_pos (3/2:ℝ)]
  rw [Real.exp_neg,←one_div]
  apply (le_div_iff₀ (Real.exp_pos (3/2:ℝ))).mpr
  linarith

theorem gaussian_total_upper (ε s : ℝ) (hs : 0<s) :
    (∫ ξ : E3, gaussianDensity ε (s^2) ξ) ≤ (4*π^5*ε^2)*(2*π)/s^5 := by
  have he : (∫ ξ : E3, gaussianDensity ε (s^2) ξ) = gaussianMoment ε (s^2) 0 := by
    simp [gaussianMoment]
  rw [he,gaussianMoment_zero ε (by positivity)]
  have hpow : (s^2)^(-(5/2:ℝ)) = (s^5)⁻¹ := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hs.le]
    rw [show (↑(2:ℕ):ℝ)*(-(5/2:ℝ)) = -(↑(5:ℕ):ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [hpow]
  have hpi : sqrt π ≤ 2 := by
    have ht := Real.sq_sqrt Real.pi_nonneg
    have hpos := Real.sqrt_nonneg π
    nlinarith [Real.pi_lt_four]
  calc
    _ ≤ 4*π^6*ε^2*(s^5)⁻¹*2 := mul_le_mul_of_nonneg_left hpi (by positivity)
    _ = _ := by ring

theorem normalized_radial_shell_bounds {s l r : ℝ} (hs : 0<s) (hl : 0≤l) (_hlr : l≤r)
    (ξ : E3) (hξ : ξ ∈ radialShell (l/s) (r/s)) :
    l^2 ≤ s^2*‖ξ‖^2 ∧ s^2*‖ξ‖^2 ≤ r^2 := by
  have hh := (radialShell_mem (l/s) (r/s) ξ).mp hξ
  have h1 : l ≤ s*‖ξ‖ := by
    exact (div_le_iff₀ hs).mp hh.1 |>.trans_eq (mul_comm _ _)
  have h2 : s*‖ξ‖ ≤ r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hs).mp hh.2 |>.le
  constructor
  · nlinarith [pow_le_pow_left₀ hl h1 2]
  · nlinarith [pow_le_pow_left₀ (show 0≤s*‖ξ‖ by positivity) h2 2]

theorem gaussian_low_shell_subset (ε s : ℝ) (hs : 0<s) :
    radialShell (2/s) ((9/4)/s) ⊆
      lowEnergyRegion (gaussianDensity ε (s^2)) ((4*π^5*ε^2)/(12*s^2)) := by
  intro ξ hx
  have hrad := normalized_radial_shell_bounds hs (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤9/4) ξ hx
  norm_num at hrad
  have hn : (ξ.ofLp 0)^2+(ξ.ofLp 1)^2 ≤ ‖ξ‖^2 := by
    have hn := EuclideanSpace.norm_sq_eq ξ
    rw [Fin.sum_univ_three] at hn
    simp only [Real.norm_eq_abs,sq_abs] at hn
    linarith [sq_nonneg (ξ.ofLp 2)]
  have hmono := xExp_antitone (show (4:ℝ) ∈ Ici 1 by norm_num) (show s^2*‖ξ‖^2 ∈ Ici 1 by
    change 1≤s^2*‖ξ‖^2; linarith [hrad.1]) hrad.1
  have hbound : s^2*‖ξ‖^2*exp (-(s^2*‖ξ‖^2)) ≤ 1/12 := hmono.trans exp_four_bound
  have hbound' : ‖ξ‖^2*exp (-(s^2*‖ξ‖^2)) ≤ 1/(12*s^2) := by
    apply (le_div_iff₀ (show 0<12*s^2 by positivity)).mpr
    nlinarith only [hbound]
  change gaussianDensity ε (s^2) ξ ≤ _
  unfold gaussianDensity
  calc
    _ ≤ (4*π^5*ε^2)*(‖ξ‖^2*exp (-(s^2*‖ξ‖^2))) := by
      rw [←mul_assoc,neg_mul]
      gcongr
    _ ≤ _ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hbound' (by positivity)

theorem gaussian_shell_integral_lower (ε s l r d : ℝ) (hs : 0<s) (hl : 0≤l) (hlr : l≤r)
    (hd : ∀ ξ ∈ radialShell (l/s) (r/s), d/s^2 ≤ gaussianWeight (s^2) 2 ξ) :
    (4*π^5*ε^2)*(2/3:ℝ)*(d/s^2)*((4*π/3)*((r/s)^3-(l/s)^3)) ≤
      ∫ ξ in radialShell (l/s) (r/s), gaussianDensity ε (s^2) ξ := by
  let S := radialShell (l/s) (r/s)
  have hSfin : volume S ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (show S ⊆ Metric.ball 0 (r/s) from sdiff_subset))
    rw [EuclideanSpace.volume_ball_fin_three]; finiteness
  have hm := setIntegral_mono_on (integrableOn_const hSfin : IntegrableOn (fun _ : E3 => d/s^2) S)
    (radial_moment_integrable (b:=s^2) (by positivity) 2).integrableOn
    (radialShell_measurable _ _) hd
  rw [setIntegral_const,measureReal_def,smul_eq_mul,radialShell_volume _ _ (by positivity) (by gcongr)] at hm
  rw [gaussian_shell_angular ε (by positivity : 0<s^2)]
  change _ ≤ (4*π^5*ε^2)*(2/3:ℝ)*(∫ ξ in S,gaussianWeight (s^2) 2 ξ)
  have h := mul_le_mul_of_nonneg_left hm (show 0≤(4*π^5*ε^2)*(2/3:ℝ) by positivity)
  linarith only [h]

theorem gaussian_low_integral (ε s : ℝ) (hs : 0<s) :
    (∫ ξ : E3, gaussianDensity ε (s^2) ξ)/100 ≤
    energyL (gaussianDensity ε (s^2)) ((4*π^5*ε^2)/(12*s^2)) := by
  have hf : Integrable (gaussianDensity ε (s^2)) := by
    simpa using gaussianMoment_integrable ε (b:=s^2) (by positivity) 0
  have hsub := gaussian_low_shell_subset ε s hs
  have hmono := setIntegral_mono_set (s:=radialShell (2/s) ((9/4)/s))
    (t:=lowEnergyRegion (gaussianDensity ε (s^2)) ((4*π^5*ε^2)/(12*s^2)))
    hf.integrableOn (Eventually.of_forall (gaussianDensity_nonneg ε (s^2))) (Eventually.of_forall hsub)
  have hlow := gaussian_shell_integral_lower ε s 2 (9/4) (4/433) hs (by norm_num) (by norm_num) (by
    intro ξ hξ
    have hh := normalized_radial_shell_bounds hs (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤9/4) ξ hξ
    norm_num at hh
    have hrad : 4/s^2 ≤ ‖ξ‖^2 := by
      apply (div_le_iff₀ (show 0<s^2 by positivity)).mpr
      nlinarith only [hh.1]
    have hexp : exp (-6) ≤ exp (-(s^2*‖ξ‖^2)) := Real.exp_le_exp.mpr (by linarith [hh.2])
    have hexp' := exp_six_bound.trans hexp
    unfold gaussianWeight
    rw [neg_mul]
    calc
      (4/433:ℝ)/s^2 = (4/s^2)*(1/433) := by ring
      _ ≤ _ := mul_le_mul hrad hexp' (by norm_num) (by positivity))
  have htotal := gaussian_total_upper ε s hs
  unfold energyL
  have hconst : (4*π^5*ε^2)*(2*π)/s^5/100 ≤
      (4*π^5*ε^2)*(2/3:ℝ)*((4/433:ℝ)/s^2)*((4*π/3)*(((9/4:ℝ)/s)^3-(2/s)^3)) := by
    have hs5 : 0<s^5 := by positivity
    apply (mul_le_mul_iff_of_pos_right hs5).mp
    have hε : 0≤π^6*ε^2 := by positivity
    field_simp [hs.ne']
    nlinarith only [hε]
  exact (div_le_div_of_nonneg_right htotal (by norm_num)).trans (hconst.trans (hlow.trans hmono))

theorem gaussian_high_integral (ε s : ℝ) (hs : 0<s) :
    (∫ ξ : E3, gaussianDensity ε (s^2) ξ)/50 ≤
    energyH (gaussianDensity ε (s^2)) ((4*π^5*ε^2)/(12*s^2)) := by
  let f := gaussianDensity ε (s^2)
  let S := radialShell (1/s) ((6/5)/s)
  let a := (4*π^5*ε^2)/(12*s^2)
  let H := highEnergyRegion f a
  have hf : Integrable f := by simpa [f] using gaussianMoment_integrable ε (b:=s^2) (by positivity) 0
  have ha : 0≤a := by dsimp [a]; positivity
  have hmS : MeasurableSet S := radialShell_measurable _ _
  have hmH : MeasurableSet H := highEnergyRegion_measurable (gaussianDensity_continuous ε _).measurable a
  have hSfin : volume S ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (show S ⊆ Metric.ball 0 ((6/5)/s) from sdiff_subset))
    rw [EuclideanSpace.volume_ball_fin_three]; finiteness
  have hiconst : Integrable (S.indicator (fun _ => 2*a)) := by
    rw [integrable_indicator_iff hmS]
    exact integrableOn_const hSfin
  have hpoint : ∀ ξ, S.indicator f ξ ≤ H.indicator f ξ + S.indicator (fun _ => 2*a) ξ := by
    intro ξ
    have hn := gaussianDensity_nonneg ε (s^2) ξ
    by_cases hξ : ξ ∈ S <;> by_cases hξH : ξ ∈ H
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξH,Set.indicator_of_mem hξ]; linarith
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_notMem hξH, Set.indicator_of_mem hξ,zero_add]
      exact le_of_lt (lt_of_not_ge hξH)
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_mem hξH,Set.indicator_of_notMem hξ,add_zero]; exact hn
    · rw [Set.indicator_of_notMem hξ,Set.indicator_of_notMem hξH,Set.indicator_of_notMem hξ]; norm_num
  have hmono := integral_mono (hf.indicator hmS) ((hf.indicator hmH).add hiconst) hpoint
  change (∫ ξ,S.indicator f ξ) ≤ ∫ ξ,H.indicator f ξ+S.indicator (fun _ => 2*a) ξ at hmono
  rw [integral_add (hf.indicator hmH) hiconst,integral_indicator hmS,integral_indicator hmH,integral_indicator hmS,
    setIntegral_const,measureReal_def,smul_eq_mul] at hmono
  have hv : (volume S).toReal = (4*π/3)*(((6/5:ℝ)/s)^3-(1/s)^3) :=
    radialShell_volume _ _ (by positivity) (by gcongr <;> norm_num)
  rw [hv] at hmono
  have hlow := gaussian_shell_integral_lower ε s 1 (6/5) (6/19) hs (by norm_num) (by norm_num) (by
    intro ξ hξ
    have hh := normalized_radial_shell_bounds hs (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)≤6/5) ξ hξ
    norm_num at hh
    have hm := xExp_antitone (show s^2*‖ξ‖^2 ∈ Ici 1 from hh.1)
      (show (3/2:ℝ) ∈ Ici 1 by norm_num) (by linarith [hh.2])
    have hexp : (6/19:ℝ) ≤ (3/2)*exp (-(3/2:ℝ)) := by nlinarith only [exp_three_half_bound]
    have hh' : (6/19:ℝ) ≤ s^2*‖ξ‖^2*exp (-(s^2*‖ξ‖^2)) := hexp.trans hm
    unfold gaussianWeight
    rw [neg_mul]
    apply (div_le_iff₀ (show 0<s^2 by positivity)).mpr
    nlinarith only [hh'])
  have htotal := gaussian_total_upper ε s hs
  change _ ≤ ∫ ξ in H, f ξ
  have hconst : (4*π^5*ε^2)*(2*π)/s^5/50 +
      ((4*π/3)*(((6/5:ℝ)/s)^3-(1/s)^3))*(2*a) ≤
      (4*π^5*ε^2)*(2/3:ℝ)*((6/19:ℝ)/s^2)*((4*π/3)*(((6/5:ℝ)/s)^3-(1/s)^3)) := by
    dsimp [a]
    have hs5 : 0<s^5 := by positivity
    apply (mul_le_mul_iff_of_pos_right hs5).mp
    have hε : 0≤π^6*ε^2 := by positivity
    field_simp [hs.ne']
    nlinarith only [hε]
  have hfinal := (div_le_div_of_nonneg_right htotal (by norm_num : (0:ℝ)≤50))
  change _ ≤ ∫ ξ in S,f ξ at hlow
  linarith only [hfinal,hconst,hlow,hmono]

theorem gaussian_Hstar_rational (ε s : ℝ) (hs : 0<s) :
    Hstar (gaussianDensity ε (s^2)) ≤ (99/100:ℝ)*(∫ ξ : E3, gaussianDensity ε (s^2) ξ) := by
  apply Hstar_le_rational (gaussianDensity_continuous ε _).measurable
    (by simpa using gaussianMoment_integrable ε (b:=s^2) (by positivity) 0)
    (gaussianDensity_nonneg ε _) ((4*π^5*ε^2)/(12*s^2))
    (gaussian_low_integral ε s hs) (gaussian_high_integral ε s hs)

#print axioms radialShell_volume
#print axioms gaussian_shell_angular
#print axioms gaussian_low_integral
#print axioms gaussian_high_integral
#print axioms gaussian_Hstar_rational


theorem Hstar_bddAbove {f : E3 → ℝ} (hf : Measurable f) (hi : Integrable f)
    (hn : ∀ ξ, 0≤f ξ) :
    BddAbove (Set.range (fun q : {q : ℝ // 0<q} =>
      q.val*(volume {ξ : E3 | q.val≤f ξ}).toReal)) := by
  refine ⟨(∫ ξ,f ξ)-deficitMin f 1,?_⟩
  rintro _ ⟨q,rfl⟩
  exact spectral_deficit_band hf hi hn 1 q.val q.property

theorem band_le_Hstar {f : E3 → ℝ} (hf : Measurable f) (hi : Integrable f)
    (hn : ∀ ξ, 0≤f ξ) {q : ℝ} (hq : 0<q) {B : Set E3}
    (hB : ∀ ξ∈B, q≤f ξ) :
    q*(volume B).toReal ≤ Hstar f := by
  have hfin := (superlevel_finite hf hi hq).ne
  have hvol := ENNReal.toReal_mono hfin (measure_mono (show B ⊆ {ξ | q≤f ξ} from hB))
  have hle := mul_le_mul_of_nonneg_left hvol hq.le
  exact hle.trans (le_ciSup (Hstar_bddAbove hf hi hn) ⟨q,hq⟩)

theorem gaussian_profile_band_cap (S : SchwartzMap E3 E3) (ε ν : ℝ) (hν : 0<ν)
    (hprofile : ∀ ξ : E3, ‖v0S S ξ‖^2 = gaussianDensity ε (2*π^2) ξ)
    {t m : ℝ} (ht : 0≤t) (hm : 0≤m) {B : Set E3}
    (hfloor : ∀ ξ∈B, m≤spectralFloor (dadoNS ν hν S) t ξ) :
    m^2*(volume B).toReal ≤ (99/100:ℝ)*Q 0 (v0S S) := by
  by_cases hz : m=0
  · simp [hz]; positivity [Q_nonneg 0 (v0S S)]
  have hmpos : 0<m := lt_of_le_of_ne hm (Ne.symm hz)
  let f := gaussianDensity ε (2*π^2)
  have hA : (∫ ξ,f ξ) = Q 0 (v0S S) := by
    rw [gaussian_profile_Q S ε hprofile]
    simp [f,gaussianMoment]
  have h1 : Integrable f := by simpa [f] using gaussianMoment_integrable ε (b:=2*π^2) (by positivity) 0
  have hB : ∀ ξ∈B, m^2≤f ξ := by
    intro ξ hx
    have h := hfloor ξ hx
    unfold spectralFloor at h
    have h2 : 0≤2*π*‖ξ‖*t*Q 0 (v0S S) := by positivity [Q_nonneg 0 (v0S S)]
    have h3 := hk_le_one (show 0≤4*π^2*ν by positivity) ht ξ
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (v0S S ξ))
    change m≤hk (4*π^2*ν) ξ t*‖v0S S ξ‖ - 2*π*‖ξ‖*t*Q 0 (v0S S) at h
    have h5 : m≤‖v0S S ξ‖ := by linarith
    change m^2≤gaussianDensity ε (2*π^2) ξ
    rw [←hprofile]
    exact pow_le_pow_left₀ hm h5 2
  have hc := band_le_Hstar (gaussianDensity_continuous ε _).measurable h1
    (gaussianDensity_nonneg ε _) (sq_pos_of_pos hmpos) hB
  let s := sqrt (2*π^2)
  have hs : 0<s := Real.sqrt_pos.2 (by positivity)
  have hsq : s^2=2*π^2 := Real.sq_sqrt (by positivity)
  have hcap := gaussian_Hstar_rational ε s hs
  rw [hsq] at hcap
  exact hc.trans (by simpa only [←hA] using hcap)

theorem gaussian_profile_no_band_rational (S : SchwartzMap E3 E3) (hν : 0<(43/20:ℝ))
    (hprofile : ∀ ξ : E3, ‖v0S S ξ‖^2 = gaussianDensity (27/10) (2*π^2) ξ) :
    ¬ PicardBandCertificate (43/20) hν S := by
  rintro ⟨t,ht,B,hBm,hBfin,m,hm,hfloor,hbudget⟩
  have hcap := gaussian_profile_band_cap S (27/10) (43/20) hν hprofile ht.1 hm hfloor
  have hcap2 := pow_le_pow_left₀ (show 0≤m^2*(volume B).toReal by positivity) hcap 2
  have hA : (Q 0 (v0S S))^2 = π^3*(27/10:ℝ)^4/2 := by
    rw [gaussian_profile_Q S _ hprofile]
    simpa using gaussianMoment_initial_sq (27/10)
  have hmargin := gaussian_margin_numeric_native
  have hT := picard_time_upper (dadoNS (43/20) hν S)
  have htime : t ≤ (43/20:ℝ)/16384 := by
    have h := ht.2.le.trans hT
    change t ≤ (4*π^2*(43/20:ℝ))/(256*π)^2 at h
    convert h using 1
    field_simp [Real.pi_ne_zero]; ring
  have hb := mul_le_mul_of_nonneg_right hmargin.le ht.1
  have hp : 0≤10*(43/20:ℝ)*(π^3/2*(27/10:ℝ)^4) := by positivity
  have hb' := hb.trans (mul_le_mul_of_nonneg_left htime hp)
  have hnumeric : 10*(43/20:ℝ)*(π^3/2*(27/10:ℝ)^4)*((43/20:ℝ)/16384)
      ≤ (199/10000:ℝ)*(Q 0 (v0S S))^2 := by
    rw [hA]
    have hp3 : 0≤π^3 := by positivity
    nlinarith only [hp3]
  have hb'' := hb'.trans hnumeric
  nlinarith only [hcap2,hb'',hbudget]

#print axioms Hstar_bddAbove
#print axioms band_le_Hstar
#print axioms gaussian_profile_band_cap
#print axioms gaussian_profile_no_band_rational


#print axioms coord_gaussian_integrable
#print axioms gaussianDensity_nonneg
#print axioms gaussianDensity_continuous
#print axioms gamma_five_half_exact
#print axioms gamma_seven_half_exact
#print axioms lowEnergyRegion_measurable
#print axioms highEnergyRegion_measurable
#print axioms superlevel_finite
#print axioms deficitMin_ge
#print axioms radialShell_mem
#print axioms radialShell_measurable
#print axioms coord_gaussian_shell_equal
#print axioms xExp_antitone
#print axioms exp_four_bound
#print axioms exp_six_bound
#print axioms exp_three_half_bound
#print axioms gaussian_total_upper
#print axioms normalized_radial_shell_bounds
#print axioms gaussian_low_shell_subset
#print axioms gaussian_shell_integral_lower


/-! ## Actual Schwartz swirl and exact Fourier-density witness -/
open scoped FourierTransform RealInnerProductSpace


noncomputable def gaussianPhi (x : E3) : ℂ := (exp (-‖x‖^2) : ℝ)

theorem gaussianPhi_continuous : Continuous gaussianPhi := by unfold gaussianPhi; fun_prop

theorem gaussianPhi_integrable : Integrable gaussianPhi := by
  apply (radial_moment_integrable (b:=1) (by norm_num) 0).mono'
    gaussianPhi_continuous.aestronglyMeasurable
  filter_upwards [] with x
  change ‖((exp (-‖x‖^2):ℝ):ℂ)‖ ≤ gaussianWeight 1 0 x
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  simp [gaussianWeight]

theorem gaussianPhi_hasFDerivAt (x : E3) :
    HasFDerivAt gaussianPhi
      ((-2*exp (-‖x‖^2)) • (Complex.ofRealCLM.comp ((innerSL ℝ) x))) x := by
  have hn := ((hasFDerivAt_id x).norm_sq).neg.exp
  have hh := Complex.ofRealCLM.hasFDerivAt.comp x hn
  convert hh using 1
  · rfl
  · ext y
    simp [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.real_smul]
    push_cast
    ring

theorem gaussianPhi_fderiv (x : E3) :
    fderiv ℝ gaussianPhi x = (-2*exp (-‖x‖^2)) • (Complex.ofRealCLM.comp ((innerSL ℝ) x)) :=
  (gaussianPhi_hasFDerivAt x).fderiv

theorem gaussianPhi_fderiv_integrable : Integrable (fderiv ℝ gaussianPhi) := by
  have hcont : Continuous (fderiv ℝ gaussianPhi) := by
    have h : ContDiff ℝ 1 gaussianPhi := by
      change ContDiff ℝ 1 (fun x : E3 => Complex.ofRealCLM (exp (-‖x‖^2)))
      exact Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ (n:=1) (E:=E3)).neg.exp
    exact h.continuous_fderiv (by norm_num)
  apply ((radial_moment_integrable (b:=1) (by norm_num) 1).const_mul 2).mono'
    hcont.aestronglyMeasurable
  filter_upwards [] with x
  rw [gaussianPhi_fderiv,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by positivity : (0:ℝ)≤2),abs_of_nonneg (Real.exp_pos _).le]
  have hCLM : ‖Complex.ofRealCLM.comp ((innerSL ℝ) x)‖ ≤ ‖x‖ := by
    calc
      _ ≤ ‖Complex.ofRealCLM‖ * ‖(innerSL ℝ) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ _ := by
        have ho : ‖Complex.ofRealCLM‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simp [Complex.ofRealCLM_apply])
        simpa using mul_le_mul_of_nonneg_right ho (norm_nonneg ((innerSL ℝ) x))
  unfold gaussianWeight
  simp only [pow_one,neg_mul,one_mul]
  calc
    _ ≤ (2*exp (-‖x‖^2))*‖x‖ := mul_le_mul_of_nonneg_left hCLM (by positivity)
    _ = _ := by ring

theorem gaussianPhi_fourier (w : E3) :
    𝓕 gaussianPhi w = ((π^(3/2:ℝ):ℝ):ℂ) * ((exp (-π^2*‖w‖^2):ℝ):ℂ) := by
  have h := fourier_gaussian_innerProductSpace (b:=1) (by norm_num) w
  have he : (fun x : E3 => Complex.exp (-1*↑‖x‖^2)) = gaussianPhi := by
    funext x
    unfold gaussianPhi
    rw [Complex.ofReal_exp]
    push_cast
    ring
  rw [he] at h
  have hdim : Module.finrank ℝ E3=3 := by simp [E3]
  rw [h,hdim]
  norm_num
  rw [Complex.ofReal_cpow Real.pi_nonneg]
  push_cast
  ring

theorem gaussianPhi_directional (x : E3) (j : Fin 3) :
    (fderiv ℝ gaussianPhi x) (ATK.LigacaoNS.e j) =
      (-2:ℂ) * (x.ofLp j : ℂ)*gaussianPhi x := by
  rw [gaussianPhi_fderiv]
  have hinner : ⟪x, ATK.LigacaoNS.e j⟫ = x.ofLp j := by
    rw [real_inner_comm]
    simp [ATK.LigacaoNS.e,EuclideanSpace.inner_single_left]
  simp [ContinuousLinearMap.comp_apply, gaussianPhi, hinner, Complex.real_smul]
  push_cast
  ring

theorem gaussianPhi_fourier_directional (w : E3) (j : Fin 3) :
    𝓕 (fun x : E3 => (-2:ℂ)*(x.ofLp j : ℂ)*gaussianPhi x) w =
      (2*↑π*Complex.I)*(w.ofLp j : ℂ) * (𝓕 gaussianPhi w) := by
  have hf := Real.fourier_fderiv gaussianPhi_integrable
    (fun x => (gaussianPhi_hasFDerivAt x).differentiableAt) gaussianPhi_fderiv_integrable
  have h := congrArg (fun F : E3 →L[ℝ] ℂ => F (ATK.LigacaoNS.e j)) (congrFun hf w)
  change (𝓕 (fderiv ℝ gaussianPhi) w) (ATK.LigacaoNS.e j) = _ at h
  rw [Real.fourier_continuousLinearMap_apply gaussianPhi_fderiv_integrable,VectorFourier.fourierSMulRight_apply] at h
  have hinner : ⟪w, ATK.LigacaoNS.e j⟫ = w.ofLp j := by
    rw [real_inner_comm]
    simp [ATK.LigacaoNS.e,EuclideanSpace.inner_single_left]
  simp_rw [gaussianPhi_directional] at h
  have hinner' : ((innerSL ℝ) w) (ATK.LigacaoNS.e j) = w.ofLp j := hinner
  simpa [hinner', Complex.real_smul,smul_eq_mul,mul_assoc] using h

#print axioms gaussianPhi_integrable
#print axioms gaussianPhi_hasFDerivAt
#print axioms gaussianPhi_fderiv_integrable
#print axioms gaussianPhi_fourier
#print axioms gaussianPhi_fourier_directional

theorem negative_norm_sq_temperate : Function.HasTemperateGrowth (fun x : E3 => -‖x‖^2) := by
  let p (j : Fin 3) := EuclideanSpace.proj (𝕜:=ℝ) j
  have hp (j : Fin 3) := (p j).hasTemperateGrowth
  have hh := (((hp 0).mul (hp 0)).add ((hp 1).mul (hp 1))).add ((hp 2).mul (hp 2))
  convert hh.neg using 1
  funext x
  have hnorm := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_three] at hnorm
  simp only [Real.norm_eq_abs,sq_abs] at hnorm
  change -‖x‖^2 = -((x.ofLp 0*x.ofLp 0+x.ofLp 1*x.ofLp 1)+x.ofLp 2*x.ofLp 2)
  rw [hnorm]
  ring

theorem temperate_finite_derivatives (g : E3 → ℝ) (hg : Function.HasTemperateGrowth g)
    (n : ℕ) : ∃ p : ℕ, ∃ C : ℝ, 1≤C ∧
      ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C*(1+‖x‖)^p := by
  induction n with
  | zero =>
    obtain ⟨p,C,hC⟩ := hg.2 0
    refine ⟨p,max 1 C,le_max_left _ _,?_⟩
    intro i hi x
    have hzero : i=0 := Nat.eq_zero_of_le_zero hi
    rw [hzero]
    exact (hC x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  | succ n ih =>
    obtain ⟨p,C,hC,h⟩ := ih
    obtain ⟨q,D,hD⟩ := hg.2 (n+1)
    refine ⟨max p q,max C (max 1 D),hC.trans (le_max_left _ _),?_⟩
    intro i hi x
    have hx : 1≤1+‖x‖ := by linarith [norm_nonneg x]
    have hd : 0≤max C (max 1 D) := by linarith [hC.trans (le_max_left C (max 1 D))]
    by_cases he : i=n+1
    · rw [he]
      calc
        _ ≤ D*(1+‖x‖)^q := hD x
        _ ≤ max C (max 1 D)*(1+‖x‖)^q := mul_le_mul_of_nonneg_right ((le_max_right 1 D).trans (le_max_right C (max 1 D))) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right p q)) hd
    · have hi' : i≤n := by omega
      calc
        _ ≤ C*(1+‖x‖)^p := h i hi' x
        _ ≤ max C (max 1 D)*(1+‖x‖)^p := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left p q)) hd

theorem iteratedDeriv_exp_exact (n : ℕ) : iteratedDeriv n exp = exp := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedDeriv_succ,ih,Real.deriv_exp]

theorem gaussian_real_decay (k n : ℕ) :
    ∃ B : ℝ, ∀ x : E3, ‖x‖^k * ‖iteratedFDeriv ℝ n (fun x : E3 => exp (-‖x‖^2)) x‖ ≤ B := by
  let g := fun x : E3 => -‖x‖^2
  have hg : Function.HasTemperateGrowth g := negative_norm_sq_temperate
  obtain ⟨p,C,hC,hCg⟩ := temperate_finite_derivatives g hg n
  let M := k+p*n
  refine ⟨(n.factorial:ℝ)*C^n*2^M*(M.factorial:ℝ)*exp 1,?_⟩
  intro x
  let D := C*(1+‖x‖)^p
  have hD : 1≤D := by
    change 1≤C*(1+‖x‖)^p
    have hp : 1≤(1+‖x‖)^p := one_le_pow₀ (by linarith [norm_nonneg x])
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hp)]
  have hcomp := norm_iteratedFDeriv_comp_le (g:=exp) (f:=g) (n:=n) Real.contDiff_exp hg.1 (by norm_num) x
    (C:=exp (g x)) (D:=D)
    (fun i _ => by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_exp_exact,Real.norm_of_nonneg (Real.exp_pos _).le])
    (fun i hi hni => (hCg i hni x).trans (by simpa [pow_one] using pow_le_pow_right₀ hD hi))
  have hmul := mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg x) k)
  have hnorm : ‖x‖^k≤(1+‖x‖)^k := pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
  have hbase : 1+‖x‖≤2*(1+‖x‖^2) := by nlinarith [sq_nonneg (‖x‖-1/2)]
  have hpow := pow_le_pow_left₀ (by positivity : 0≤1+‖x‖) hbase M
  rw [mul_pow] at hpow
  have hfactor : (1+‖x‖^2)^M ≤ (M.factorial:ℝ)*exp (1+‖x‖^2) := by
    have h := Real.pow_div_factorial_le_exp (1+‖x‖^2) (by positivity) M
    have hn : 0<(M.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos M
    exact (div_le_iff₀ hn).mp h |>.trans_eq (mul_comm _ _)
  have hdec : (1+‖x‖)^M * exp (-‖x‖^2) ≤ 2^M*(M.factorial:ℝ)*exp 1 := by
    calc
      _ ≤ (2^M*(1+‖x‖^2)^M)*exp (-‖x‖^2) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ ≤ (2^M*((M.factorial:ℝ)*exp (1+‖x‖^2)))*exp (-‖x‖^2) := by gcongr
      _ = _ := by
        have he : exp (1+‖x‖^2)*exp (-‖x‖^2) = exp 1 := by rw [←Real.exp_add]; congr 1; ring
        calc
          _ = 2^M*(M.factorial:ℝ)*(exp (1+‖x‖^2)*exp (-‖x‖^2)) := by ring
          _ = _ := by rw [he]
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (exp ∘ g) x‖ ≤ _
  calc
    _ ≤ ‖x‖^k*((n.factorial:ℝ)*exp (g x)*D^n) := hmul
    _ ≤ (1+‖x‖)^k*((n.factorial:ℝ)*exp (g x)*D^n) := by gcongr
    _ = (n.factorial:ℝ)*C^n*((1+‖x‖)^M*exp (-‖x‖^2)) := by
      unfold D M g
      rw [mul_pow,←pow_mul,pow_add]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hdec (show 0≤(n.factorial:ℝ)*C^n by positivity)
      linarith only [h]

noncomputable def gaussianScalarSchwartz : SchwartzMap E3 ℝ :=
  ⟨fun x => exp (-‖x‖^2), (Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg), gaussian_real_decay⟩

theorem gaussianScalarSchwartz_apply (x : E3) :
    gaussianScalarSchwartz x = exp (-‖x‖^2) := rfl

noncomputable def gaussianSwirl (ε : ℝ) : SchwartzMap E3 E3 :=
  ε • ((SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight (ATK.LigacaoNS.e 0)))
      (LineDeriv.lineDerivOp (ATK.LigacaoNS.e 1) gaussianScalarSchwartz)
    - (SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight (ATK.LigacaoNS.e 1)))
      (LineDeriv.lineDerivOp (ATK.LigacaoNS.e 0) gaussianScalarSchwartz))

theorem gaussianScalar_derivative (x : E3) (j : Fin 3) :
    (LineDeriv.lineDerivOp (ATK.LigacaoNS.e j) gaussianScalarSchwartz) x =
      -2*(x.ofLp j)*exp (-‖x‖^2) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : HasFDerivAt (fun x : E3 => exp (-‖x‖^2)) (exp (-‖x‖^2) • -((2:ℕ) • (innerSL ℝ) x)) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id, Pi.neg_apply] using ((hasFDerivAt_id x).norm_sq).neg.exp
  change (fderiv ℝ (fun x : E3 => exp (-‖x‖^2)) x) _ = _
  rw [hf.fderiv]
  have hi : ((innerSL ℝ) x) (ATK.LigacaoNS.e j) = x.ofLp j := by
    rw [innerSL_apply_apply,real_inner_comm]
    simp [ATK.LigacaoNS.e,EuclideanSpace.inner_single_left]
  simp [hi]; ring

theorem gaussianSwirl_component (ε : ℝ) (x : E3) (j : Fin 3) :
    (gaussianSwirl ε x).ofLp j =
      if j=0 then -2*ε*x.ofLp 1*exp (-‖x‖^2)
      else if j=1 then 2*ε*x.ofLp 0*exp (-‖x‖^2) else 0 := by
  unfold gaussianSwirl
  rw [smul_apply,sub_apply]
  simp only [SchwartzMap.postcompCLM_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,gaussianScalar_derivative]
  fin_cases j <;> simp [ATK.LigacaoNS.e] <;> ring

#print axioms gaussian_real_decay
#print axioms gaussianScalarSchwartz
#print axioms gaussianSwirl
#print axioms gaussianSwirl_component


theorem fourier_scalar_const_mul (z : ℂ) (f : E3 → ℂ) (w : E3) :
    𝓕 (fun x => z*f x) w = z*𝓕 f w := by
  rw [Real.fourier_eq',Real.fourier_eq',←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul]
  ring

theorem v0S_coordinate (S : SchwartzMap E3 E3) (w : E3) (j : Fin 3) :
    (v0S S w).ofLp j = 𝓕 (fun x : E3 => ((S x).ofLp j : ℂ)) w := by
  rw [v0S_eq,Real.fourier_eq,proj_integral ((Real.fourierIntegral_convergent_iff w).mpr (u0c S).integrable),Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [Circle.smul_def,PiLp.smul_apply,u0c_apply,cx_apply,smul_eq_mul]

theorem gaussianSwirl_fourier_component (ε : ℝ) (w : E3) (j : Fin 3) :
    (v0S (gaussianSwirl ε) w).ofLp j =
      if j=0 then (2*↑π*Complex.I)*(ε:ℂ)*(w.ofLp 1 : ℂ)*(𝓕 gaussianPhi w)
      else if j=1 then -(2*↑π*Complex.I)*(ε:ℂ)*(w.ofLp 0 : ℂ)*(𝓕 gaussianPhi w) else 0 := by
  rw [v0S_coordinate]
  fin_cases j
  · simp only [Fin.isValue,Fin.reduceFinMk,ite_true]
    have he : (fun x : E3 => (((gaussianSwirl ε x).ofLp 0):ℂ)) =
        fun x : E3 => (ε:ℂ)*((-2:ℂ)*(x.ofLp 1 : ℂ)*gaussianPhi x) := by
      funext x
      rw [gaussianSwirl_component]
      simp [gaussianPhi]
      ring
    rw [he,fourier_scalar_const_mul,gaussianPhi_fourier_directional]
    ring
  · simp only [Fin.isValue,Fin.reduceFinMk,Fin.reduceEq,ite_false,ite_true]
    have he : (fun x : E3 => (((gaussianSwirl ε x).ofLp 1):ℂ)) =
        fun x : E3 => (-ε:ℂ)*((-2:ℂ)*(x.ofLp 0 : ℂ)*gaussianPhi x) := by
      funext x
      rw [gaussianSwirl_component]
      simp [gaussianPhi]
      ring
    rw [he,fourier_scalar_const_mul,gaussianPhi_fourier_directional]
    ring
  · simp only [Fin.isValue,Fin.reduceFinMk,Fin.reduceEq,ite_false]
    have he : (fun x : E3 => (((gaussianSwirl ε x).ofLp 2):ℂ)) = 0 := by
      funext x
      rw [gaussianSwirl_component]
      simp
    rw [he]
    simp [Real.fourier_eq']

theorem gaussianPhi_fourier_norm_sq (w : E3) :
    ‖𝓕 gaussianPhi w‖^2 = π^3*exp (-2*π^2*‖w‖^2) := by
  rw [gaussianPhi_fourier,Complex.norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
  have hp : (π^(3/2:ℝ))^2 = π^3 := by
    rw [pow_two,←Real.rpow_add Real.pi_pos,show (3/2:ℝ)+3/2=(↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [hp,←Real.exp_nat_mul]
  norm_num
  ring

theorem gaussianSwirl_profile (ε : ℝ) (w : E3) :
    ‖v0S (gaussianSwirl ε) w‖^2 = gaussianDensity ε (2*π^2) w := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [gaussianSwirl_fourier_component,Fin.isValue,Fin.reduceEq,ite_true,ite_false,norm_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero]
  simp only [Complex.norm_mul,Complex.norm_I,mul_one,norm_neg,Complex.norm_real,mul_pow]
  simp only [Real.norm_eq_abs,sq_abs,gaussianPhi_fourier_norm_sq]
  have htwo : ‖(2:ℂ)‖=(2:ℝ) := by norm_num
  rw [htwo]
  unfold gaussianDensity
  ring

theorem gaussianSwirl_nonzero {ε : ℝ} (hε : ε≠0) :
    (gaussianSwirl ε : E3 → E3) ≠ (fun _ => 0) := by
  intro h
  have hx := congrArg (fun f : E3 → E3 => (f (ATK.LigacaoNS.e 1)).ofLp 0) h
  change (gaussianSwirl ε (ATK.LigacaoNS.e 1)).ofLp 0 = 0 at hx
  rw [gaussianSwirl_component] at hx
  simp [ATK.LigacaoNS.e] at hx
  exact hε hx

theorem gaussianSwirl_excludes_current_cover (hν : 0<(43/20:ℝ)) :
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData (43/20) (gaussianSwirl (27/10)) ∧
    T₀ (dadoNS (43/20) hν (gaussianSwirl (27/10))).c (dadoNS (43/20) hν (gaussianSwirl (27/10))).M₀ <
      safeTime (4*π^2*(43/20:ℝ)) (Q 0 (v0S (gaussianSwirl (27/10)))) ∧
    ¬ PicardIntegratedCertificate (43/20) hν (gaussianSwirl (27/10)) :=
  gaussian_profile_excludes_current_cover _ hν (gaussianSwirl_profile _)

#print axioms gaussianSwirl_fourier_component
#print axioms gaussianSwirl_profile
#print axioms gaussianSwirl_nonzero
#print axioms gaussianSwirl_excludes_current_cover


theorem gaussian_coordinate_deriv (x : E3) (i j : Fin 3) :
    (fderiv ℝ (fun y : E3 => y.ofLp i * exp (-‖y‖^2)) x) (ATK.LigacaoNS.e j) =
      ((if j=i then 1 else 0 : ℝ)-2*x.ofLp i*x.ofLp j)*exp (-‖x‖^2) := by
  have hf : HasFDerivAt (fun x : E3 => exp (-‖x‖^2)) (exp (-‖x‖^2) • -((2:ℕ) • (innerSL ℝ) x)) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id, Pi.neg_apply] using ((hasFDerivAt_id x).norm_sq).neg.exp
  have hp := (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt (x:=x)
  have h := hp.mul hf
  change HasFDerivAt (fun y : E3 => y.ofLp i * exp (-‖y‖^2)) _ x at h
  rw [h.fderiv]
  have hi : ((innerSL ℝ) x) (ATK.LigacaoNS.e j) = x.ofLp j := by
    rw [innerSL_apply_apply,real_inner_comm]
    simp [ATK.LigacaoNS.e,EuclideanSpace.inner_single_left]
  by_cases hij : i=j
  · subst j; simp [hi,ATK.LigacaoNS.e]; ring
  · have hji : j≠i := Ne.symm hij
    simp [hi,ATK.LigacaoNS.e,hij,hji]; ring

theorem swirl_proj_deriv (S : SchwartzMap E3 E3) (x : E3) (j : Fin 3) :
    ((fderiv ℝ (S : E3 → E3) x) (ATK.LigacaoNS.e j)).ofLp j =
      (fderiv ℝ (fun y : E3 => (S y).ofLp j) x) (ATK.LigacaoNS.e j) := by
  have h := ((EuclideanSpace.proj (𝕜:=ℝ) j).hasFDerivAt).comp x S.differentiableAt.hasFDerivAt
  change HasFDerivAt (fun y : E3 => (S y).ofLp j) _ x at h
  rw [h.fderiv]
  rfl

theorem gaussianSwirl_div_free (ε : ℝ) (x : E3) : ATK.LigacaoNS.div (gaussianSwirl ε) x = 0 := by
  unfold ATK.LigacaoNS.div ATK.LigacaoNS.dX
  rw [Fin.sum_univ_three,swirl_proj_deriv,swirl_proj_deriv,swirl_proj_deriv]
  have he0 : (fun y : E3 => (gaussianSwirl ε y).ofLp 0) =
        fun y : E3 => (-2*ε)*(y.ofLp 1*exp (-‖y‖^2)) := by
    funext y; rw [gaussianSwirl_component]; norm_num; ring
  have he1 : (fun y : E3 => (gaussianSwirl ε y).ofLp 1) =
        fun y : E3 => (2*ε)*(y.ofLp 0*exp (-‖y‖^2)) := by
    funext y; rw [gaussianSwirl_component]; norm_num; ring
  have he2 : (fun y : E3 => (gaussianSwirl ε y).ofLp 2) = fun _ : E3 => 0 := by
    funext y; rw [gaussianSwirl_component]; norm_num
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun y : E3 => y.ofLp i * exp (-‖y‖^2)) x := by
    exact (EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt.mul
      ((Real.contDiff_exp.comp (contDiff_norm_sq ℝ (n:=1) (E:=E3)).neg).differentiable (by norm_num : (1:WithTop ℕ∞)≠0) x)
  rw [he0,he1,he2,fderiv_const_mul (hd 1),fderiv_const_mul (hd 0)]
  simp only [smul_apply,smul_eq_mul]
  rw [gaussian_coordinate_deriv,gaussian_coordinate_deriv]
  simp
  ring

theorem gaussianSwirl_critical_exact (ε : ℝ) :
    (∫ ξ : E3, ‖ξ‖ * ‖v0S (gaussianSwirl ε) ξ‖^2) = 4/3*ε^2 := by
  simp_rw [gaussianSwirl_profile]
  have h := gaussianMoment_initial_critical ε
  simpa [gaussianMoment] using h

theorem gaussianSwirl_critical_small :
    (∫ ξ : E3, ‖ξ‖ * ‖v0S (gaussianSwirl (27/10)) ξ‖^2) < π*(43/20:ℝ)^2 := by
  rw [gaussianSwirl_critical_exact]
  exact gaussian_critical_numeric

/-- Concrete nonempty residual datum: the actual Schwartz field, not a free
parameter or an abstract density. The critical small-data *inequality* is
verified; the critical PDE continuation theorem is still required. -/
theorem gaussianSwirl_residual_nonempty :
    ∃ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3),
      (∀ x, ATK.LigacaoNS.div S x=0) ∧ (S : E3 → E3) ≠ (fun _ => 0) ∧
      ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S ∧
      T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ < safeTime (4*π^2*ν) (Q 0 (v0S S)) ∧
      ¬ PicardIntegratedCertificate ν hν S ∧
      (∫ ξ : E3, ‖ξ‖*‖v0S S ξ‖^2) < π*ν^2 := by
  have hν : 0<(43/20:ℝ) := by norm_num
  have h := gaussianSwirl_excludes_current_cover hν
  exact ⟨43/20,hν,gaussianSwirl (27/10),gaussianSwirl_div_free _,gaussianSwirl_nonzero (by norm_num),
    h.1,h.2.1,h.2.2,gaussianSwirl_critical_small⟩

#print axioms gaussianSwirl_div_free
#print axioms gaussianSwirl_critical_exact
#print axioms gaussianSwirl_residual_nonempty

theorem gaussianSwirl_no_band_rational (hν : 0<(43/20:ℝ)) :
    ¬ PicardBandCertificate (43/20) hν (gaussianSwirl (27/10)) :=
  gaussian_profile_no_band_rational _ hν (gaussianSwirl_profile _)

/-- The Gaussian also lies below the threshold from the angularly improved
Fourier convolution estimate, if that PDE estimate is established. This
theorem is only the exact numerical comparison, not that analytic estimate. -/
theorem gaussianSwirl_angular_threshold :
    (∫ ξ : E3, ‖ξ‖ * ‖v0S (gaussianSwirl (27/10)) ξ‖^2) < 8*(43/20:ℝ)^2/π := by
  rw [gaussianSwirl_critical_exact,lt_div_iff₀ Real.pi_pos]
  nlinarith [Real.pi_lt_d2]

#print axioms gaussianSwirl_no_band_rational
#print axioms gaussianSwirl_angular_threshold

#print axioms gaussianPhi
#print axioms gaussianPhi_continuous
#print axioms gaussianPhi_fderiv
#print axioms gaussianPhi_directional
#print axioms negative_norm_sq_temperate
#print axioms temperate_finite_derivatives
#print axioms iteratedDeriv_exp_exact
#print axioms gaussianScalarSchwartz_apply
#print axioms gaussianScalar_derivative
#print axioms fourier_scalar_const_mul
#print axioms v0S_coordinate
#print axioms gaussianPhi_fourier_norm_sq
#print axioms gaussian_coordinate_deriv
#print axioms swirl_proj_deriv
#print axioms gaussianSwirl_critical_small

end ATK.NSSpectralEnergyWindow
