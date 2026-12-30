import ATK.NSEnergySafeEntry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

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
    EnstrophyAPrioriBoundQ modeloNS ↔ HighDataNoSpectralBand :=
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
    EnstrophyAPrioriBoundQ modeloNS ↔ HighDataNoIntegratedFloor :=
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


/-! ## Exact angular Riesz kernel, critical Fourier estimates, and strict residual discharge -/


/-- The signed vector perpendicular to the divergence-free Fourier factor.
The exact origin is retained, rather than divided by a fictitious radius. -/
noncomputable def angularTransverse (ξ η : E3) : E3 :=
  ξ - (⟪ξ,η⟫ / ‖η‖^2) • η

theorem angularTransverse_zero (ξ : E3) : angularTransverse ξ 0=ξ := by simp [angularTransverse]

theorem ip_smul_left_real (r : ℝ) (η : E3) (z : C3) :
    ip (r • η) z = (r:ℂ)*ip η z := by
  simp [ip,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]

theorem angularTransverse_ip (ξ η : E3) (z : C3) (h : ip η z=0) :
    ip (angularTransverse ξ η) z = ip ξ z := by
  rw [angularTransverse,ip_sub_left,ip_smul_left_real,h,mul_zero,sub_zero]

theorem angularTransverse_orthogonal (ξ η : E3) :
    ⟪angularTransverse ξ η,η⟫=0 := by
  by_cases hη : η=0
  · simp [hη]
  have hn : ‖η‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hη)
  rw [angularTransverse,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem angularTransverse_norm_sq (ξ η : E3) :
    ‖angularTransverse ξ η‖^2=‖ξ‖^2-⟪ξ,η⟫^2/‖η‖^2 := by
  by_cases hη : η=0
  · simp [hη,angularTransverse_zero]
  have hn : ‖η‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hη)
  rw [angularTransverse,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp
  ring

theorem angularTransverse_norm_le (ξ η : E3) : ‖angularTransverse ξ η‖≤‖ξ‖ := by
  have h := angularTransverse_norm_sq ξ η
  have hnn : 0≤⟪ξ,η⟫^2/‖η‖^2 := by positivity
  nlinarith [norm_nonneg (angularTransverse ξ η),norm_nonneg ξ]

theorem norm_ip_le_transverse (ξ η : E3) (z : C3) (h : ip η z=0) :
    ‖ip ξ z‖≤‖angularTransverse ξ η‖*‖z‖ := by
  rw [←angularTransverse_ip ξ η z h]
  exact norm_ip_le _ _

theorem angularTransverse_measurable (ξ : E3) : Measurable (angularTransverse ξ) := by
  unfold angularTransverse
  exact measurable_const.sub ((continuous_const.inner continuous_id).measurable.div (continuous_norm.pow 2).measurable |>.smul measurable_id)

noncomputable def angularConvolution (f : E3 → C3) (ξ : E3) : ℝ :=
  ∫ η, ‖angularTransverse ξ (ξ-η)‖*‖f (ξ-η)‖*‖f η‖

theorem angularConvolution_integrable {f : E3 → C3} (hf : Continuous f) {C : ℝ}
    (hC : Cota 4 C f) (ξ : E3) :
    Integrable (fun η => ‖angularTransverse ξ (ξ-η)‖*‖f (ξ-η)‖*‖f η‖) := by
  have hconv := integrable_conv (f:=fun ζ => ‖f ζ‖) (g:=fun ζ => ‖f ζ‖)
    hf.norm.aestronglyMeasurable hf.norm.aestronglyMeasurable
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hC hC ξ
  have hsub : Measurable (fun η : E3 => ξ-η) := measurable_const.sub measurable_id
  have hm := ((angularTransverse_measurable ξ).comp hsub).norm
  have hm' : AEStronglyMeasurable (fun η => ‖angularTransverse ξ (ξ-η)‖*‖f (ξ-η)‖*‖f η‖) volume := ((hm.mul (hf.norm.measurable.comp hsub)).mul hf.norm.measurable).aestronglyMeasurable
  apply (hconv.const_mul ‖ξ‖).mono' hm'
  filter_upwards [] with η
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ‖ξ‖*‖f (ξ-η)‖*‖f η‖ := by gcongr; exact angularTransverse_norm_le _ _
    _ = _ := by ring

theorem norm_Bq_le_angular {f : E3 → C3} (hf : Continuous f) {C : ℝ}
    (hC : Cota 4 C f) (hd : ∀ η, ip η (f η)=0) (ξ : E3) :
    ‖Bq f ξ‖≤2*π*angularConvolution f ξ := by
  have hN : ‖nl f f ξ‖≤angularConvolution f ξ := by
    unfold nl angularConvolution
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono (integrable_nl hf hf hC hC ξ).norm (angularConvolution_integrable hf hC ξ) fun η => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_ip_le_transverse ξ (ξ-η) (f (ξ-η)) (hd _)) (norm_nonneg _)
  exact (norm_Bq_le_nl f ξ).trans (mul_le_mul_of_nonneg_left hN (by positivity))

/-- Exact Feynman parameter identity, no a=b exception or singular quotient
on the compact parameter interval for strictly positive a and b. -/
theorem feynman_sq_left {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (1:ℝ)/(a^2*b) = ∫ t in (0:ℝ)..1, 2*t/(t*a+(1-t)*b)^3 := by
  let d := fun t : ℝ => t*a+(1-t)*b
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<d t := by
    dsimp [d]
    by_cases hz : t=0
    · simpa [hz] using hb
    · have htp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      exact add_pos_of_pos_of_nonneg (mul_pos htp ha) (mul_nonneg (sub_nonneg.mpr ht.2) hb.le)
  have hder (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => t^2/(b*(d t)^2)) (2*t/(d t)^3) t := by
    have ht' : t∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht
    have hdt : HasDerivAt d (a-b) t := by
      unfold d
      convert ((hasDerivAt_id t).mul_const a).add (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const b) using 1
      · rfl
      · ring
    have hden := (hdt.pow 2).const_mul b
    have hdenz : b*d t^2≠0 := mul_ne_zero hb.ne' (pow_ne_zero _ (hd t ht').ne')
    have he := ((hasDerivAt_id t).pow 2).div hden hdenz
    simp only [Pi.pow_apply, id_eq, Nat.reduceSubDiff, Nat.cast_ofNat, pow_one, mul_one] at he
    change HasDerivAt (fun t : ℝ => t^2/(b*d t^2)) ((2*t*(b*d t^2)-t^2*(b*(2*d t*(a-b))))/(b*d t^2)^2) t at he
    convert he using 1
    have hh : d t=t*a+(1-t)*b := rfl
    field_simp [hb.ne', (hd t ht').ne']
    rw [hh]
    ring
  have hcont : ContinuousOn (fun t : ℝ => 2*t/(d t)^3) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    apply (continuous_const.mul continuous_id).continuousOn.div
      (by unfold d; fun_prop)
    intro t ht
    exact pow_ne_zero _ (hd t ht).ne'
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  change _ = ∫ t in (0:ℝ)..1, 2*t/(d t)^3
  rw [hI]
  simp [d]
  ring

#print axioms angularTransverse_zero
#print axioms ip_smul_left_real
#print axioms angularTransverse_ip
#print axioms angularTransverse_orthogonal
#print axioms angularTransverse_norm_sq
#print axioms angularTransverse_norm_le
#print axioms norm_ip_le_transverse
#print axioms angularTransverse_measurable
#print axioms angularConvolution_integrable
#print axioms norm_Bq_le_angular
#print axioms feynman_sq_left

/-- Radial rational integrand after the positive Feynman shift. -/
noncomputable def radialRational1 (x : ℝ) : ℝ := x^4/(1+x^2)^3

theorem radialRational1_integrable : Integrable radialRational1 := by
  apply integrable_inv_one_add_sq.mono'
    (show Continuous radialRational1 by unfold radialRational1; exact (continuous_id.pow 4).div ((continuous_const.add (continuous_id.pow 2)).pow 3) (fun x => by positivity)).aestronglyMeasurable
  filter_upwards [] with x
  unfold radialRational1
  rw [Real.norm_of_nonneg (by positivity),←one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : x^4 ≤ (1+x^2)^2 := by nlinarith [sq_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_right h (show 0≤1+x^2 by positivity)]

noncomputable def radialPrimitive (x : ℝ) : ℝ :=
  3/8*arctan x - 5/8*(x/(1+x^2)) + 1/4*(x/(1+x^2)^2)

theorem radialPrimitive_deriv (x : ℝ) : HasDerivAt radialPrimitive (radialRational1 x) x := by
  have hden : HasDerivAt (fun x : ℝ => 1+x^2) (2*x) x := by
    have h := (hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)
    convert h using 1
    · rfl
    · norm_num
  have hz : (1+x^2:ℝ) ≠ 0 := by positivity
  have h₁ := ((hasDerivAt_id x).div hden hz).const_mul (5/8:ℝ)
  have h₂ := ((hasDerivAt_id x).div (hden.pow 2) (pow_ne_zero _ hz)).const_mul (1/4:ℝ)
  have h := (((Real.hasDerivAt_arctan x).const_mul (3/8:ℝ)).sub h₁).add h₂
  simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,mul_one] at h
  convert h using 1
  · rfl
  · unfold radialRational1
    field_simp [hz]
    ring

theorem radial_primitive_zero : radialPrimitive 0=0 := by simp [radialPrimitive]

theorem radialFrac_tendsto_zero :
    Tendsto (fun x : ℝ => x/(1+x^2)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [←one_div]
    apply (div_le_div_iff₀ (by positivity) hx).mpr
    nlinarith

theorem radialFrac2_tendsto_zero :
    Tendsto (fun x : ℝ => x/(1+x^2)^2) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds radialFrac_tendsto_zero
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    apply div_le_div_of_nonneg_left hx (by positivity)
    nlinarith [sq_nonneg x]

theorem radialPrimitive_tendsto : Tendsto radialPrimitive atTop (𝓝 (3*π/16)) := by
  have ha : Tendsto arctan atTop (𝓝 (π/2)) := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h := ((ha.const_mul (3/8:ℝ)).sub (radialFrac_tendsto_zero.const_mul (5/8:ℝ))).add (radialFrac2_tendsto_zero.const_mul (1/4:ℝ))
  convert h using 1
  · rfl
  · ring

theorem radialRational1_integral :
    (∫ x in Ioi (0:ℝ), radialRational1 x) = 3*π/16 := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 radialRational1_integrable.integrableOn (tendsto_id : Tendsto id atTop atTop)
  have he (b : ℝ) : (∫ x in (0:ℝ)..b, radialRational1 x) = radialPrimitive b := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => radialPrimitive_deriv x) radialRational1_integrable.intervalIntegrable,
      radial_primitive_zero,sub_zero]
  simp_rw [id_eq,he] at h
  exact tendsto_nhds_unique h radialPrimitive_tendsto

noncomputable def radialRational3D (δ : ℝ) (x : E3) : ℝ :=
  ‖x‖^2/(‖x‖^2+δ)^3

theorem radialRational3D_one_integrable : Integrable (radialRational3D 1) := by
  unfold radialRational3D
  rw [integrable_fun_norm_addHaar volume (f:=fun r : ℝ => r^2/(r^2+1)^3)]
  have hdim : Module.finrank ℝ E3=3 := by simp [E3]
  rw [hdim]
  refine radialRational1_integrable.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro x hx
  unfold radialRational1
  simp only [Nat.reduceSubDiff,smul_eq_mul]
  ring

theorem radialRational3D_one_integral :
    (∫ x : E3, radialRational3D 1 x) = 3*π^2/4 := by
  unfold radialRational3D
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => r^2/(r^2+1)^3)]
  have hdim : Module.finrank ℝ E3=3 := by simp [E3]
  rw [hdim,measureReal_def,EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0≤π*4/3),smul_eq_mul]
  have h : (∫ r in Ioi (0:ℝ), r^2*(r^2/(r^2+1)^3)) =
    ∫ r in Ioi (0:ℝ), radialRational1 r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    unfold radialRational1
    ring
  rw [h,radialRational1_integral]
  ring

theorem radialRational3D_scale (s : ℝ) (hs : 0<s) (x : E3) :
    radialRational3D (s^2) (s • x) = (s^4)⁻¹*radialRational3D 1 x := by
  unfold radialRational3D
  rw [norm_smul,Real.norm_of_nonneg hs.le,mul_pow]
  field_simp [hs.ne']

theorem radialRational3D_integrable {δ : ℝ} (hδ : 0<δ) : Integrable (radialRational3D δ) := by
  let s := sqrt δ
  have hs : 0<s := Real.sqrt_pos.2 hδ
  have hsq : s^2=δ := Real.sq_sqrt hδ.le
  have h : Integrable (fun x : E3 => radialRational3D δ (s • x)) := by
    rw [←hsq]
    simp_rw [radialRational3D_scale s hs]
    exact radialRational3D_one_integrable.const_mul _
  have h' := h.comp_smul (inv_ne_zero hs.ne')
  apply h'.congr
  filter_upwards [] with x
  simp [smul_smul,hs.ne']

theorem radialRational3D_integral {δ : ℝ} (hδ : 0<δ) :
    (∫ x : E3, radialRational3D δ x) = 3*π^2/(4*sqrt δ) := by
  let s := sqrt δ
  have hs : 0<s := Real.sqrt_pos.2 hδ
  have hsq : s^2=δ := Real.sq_sqrt hδ.le
  have h := Measure.integral_comp_smul (volume : Measure E3) (radialRational3D δ) s
  have hdim : Module.finrank ℝ E3=3 := by simp [E3]
  rw [hdim,abs_of_pos (by positivity),smul_eq_mul] at h
  have he : (fun x : E3 => radialRational3D δ (s • x)) = fun x => (s^4)⁻¹*radialRational3D 1 x := by
    funext x; rw [←hsq, radialRational3D_scale s hs]
  rw [he,integral_const_mul,radialRational3D_one_integral] at h
  change _ = 3*π^2/(4*s)
  apply (mul_left_cancel₀ (show (s^3)⁻¹≠0 by positivity))
  rw [←h]
  field_simp [hs.ne']

#print axioms radialRational1_integrable
#print axioms radialPrimitive_deriv
#print axioms radialRational1_integral
#print axioms radialRational3D_one_integral
#print axioms radialRational3D_integrable
#print axioms radialRational3D_integral


/-- A concrete Householder isometry between equal-norm real directions. -/
theorem equal_norm_direction_rotation (x y : E3) (h : ‖x‖=‖y‖) :
    ∃ U : E3 ≃ₗᵢ[ℝ] E3, U x=y := by
  by_cases hz : x+y=0
  · refine ⟨LinearIsometryEquiv.neg ℝ,?_⟩
    change -x=y
    exact neg_eq_of_add_eq_zero_right hz
  · let U := (ℝ ∙ (x+y)).reflection
    refine ⟨U,?_⟩
    have hnorm : ‖x+y‖^2 = 2*⟪x+y,x⟫ := by
      rw [norm_add_sq_real,inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm x y,←h]
      ring
    have hn : ‖x+y‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
    have hhalf : ⟪x+y,x⟫/‖x+y‖^2=(1/2:ℝ) := by
      apply (div_eq_iff hn).mpr
      linarith
    change (ℝ ∙ (x+y)).reflection x=y
    rw [Submodule.reflection_singleton_apply]
    change (2:ℕ) • ((⟪x+y,x⟫/‖x+y‖^2:ℝ) • (x+y)) - x = y
    rw [hhalf,two_nsmul,←add_smul]
    norm_num

theorem angularTransverse_rotate (U : E3 ≃ₗᵢ[ℝ] E3) (x ξ : E3) :
    angularTransverse (U x) (U ξ) = U (angularTransverse x ξ) := by
  unfold angularTransverse
  rw [U.inner_map_map,U.norm_map,U.map_sub,U.map_smul]

theorem angularTransverse_scale_dir (x ξ : E3) (a : ℝ) (ha : a≠0) :
    angularTransverse x (a • ξ)=angularTransverse x ξ := by
  by_cases hz : ξ=0
  · simp [hz,angularTransverse_zero]
  have hn : ‖ξ‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  unfold angularTransverse
  rw [real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,smul_smul]
  congr 2
  field_simp

theorem basis_e2_norm : ‖(ATK.LigacaoNS.e 2)‖=1 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  norm_num [ATK.LigacaoNS.e]

theorem basis_e2_transverse_sq (x : E3) :
    ‖angularTransverse x (ATK.LigacaoNS.e 2)‖^2=(x.ofLp 0)^2+(x.ofLp 1)^2 := by
  rw [angularTransverse_norm_sq,basis_e2_norm]
  have hinner : ⟪x, ATK.LigacaoNS.e 2⟫=x.ofLp 2 := by
    rw [real_inner_comm]; simp [ATK.LigacaoNS.e,EuclideanSpace.inner_single_left]
  rw [hinner,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [Real.norm_eq_abs,sq_abs]

noncomputable def rationalCoordWeight (δ : ℝ) (j : Fin 3) (x : E3) : ℝ :=
  (x.ofLp j)^2/(‖x‖^2+δ)^3

theorem rationalCoordWeight_integrable {δ : ℝ} (hδ : 0<δ) (j : Fin 3) :
    Integrable (rationalCoordWeight δ j) := by
  have hm : Measurable (rationalCoordWeight δ j) := by unfold rationalCoordWeight; fun_prop
  apply (radialRational3D_integrable hδ).mono' hm.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (by unfold rationalCoordWeight; positivity)]
  unfold rationalCoordWeight radialRational3D
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := EuclideanSpace.norm_sq_eq x
  have h := Finset.single_le_sum (f:=fun i : Fin 3 => ‖x.ofLp i‖^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  rw [←hh,Real.norm_eq_abs,sq_abs] at h
  exact h

theorem rationalCoordWeight_equal (δ : ℝ) (i j : Fin 3) :
    (∫ x, rationalCoordWeight δ i x) = ∫ x, rationalCoordWeight δ j x := by
  let U : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have h := U.measurePreserving.integral_comp U.toMeasurableEquiv.measurableEmbedding (rationalCoordWeight δ j)
  have hcoord (x : E3) : (U x).ofLp j = x.ofLp i := by
    change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) x).ofLp j=_
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    simp [Equiv.piCongrLeft']
  simpa only [rationalCoordWeight,hcoord,U.norm_map] using h

theorem rationalCoordWeight_sum (δ : ℝ) (x : E3) :
    radialRational3D δ x = rationalCoordWeight δ 0 x + rationalCoordWeight δ 1 x + rationalCoordWeight δ 2 x := by
  unfold radialRational3D rationalCoordWeight
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  have hn : (x.ofLp 0)^2+(x.ofLp 1)^2+(x.ofLp 2)^2 = ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [Real.norm_eq_abs,sq_abs]
  -- only the numerator needs to be expanded; denominators remain the original norm
  rw [hn]
  rw [←add_div,←add_div,hn]

theorem basis_transverse_radial_integral {δ : ℝ} (hδ : 0<δ) :
    (∫ x : E3, ‖angularTransverse x (ATK.LigacaoNS.e 2)‖^2/(‖x‖^2+δ)^3) =
      π^2/(2*sqrt δ) := by
  let F := rationalCoordWeight δ
  have hI (j : Fin 3) : Integrable (F j) := rationalCoordWeight_integrable hδ j
  have hsum : (∫ x,radialRational3D δ x) =
      (∫ x,F 0 x)+(∫ x,F 1 x)+(∫ x,F 2 x) := by
    rw [←integral_add (hI 0) (hI 1)]
    change _ = (∫ x, (F 0+F 1) x)+(∫ x,F 2 x)
    rw [←integral_add ((hI 0).add (hI 1)) (hI 2)]
    exact integral_congr_ae (Eventually.of_forall (rationalCoordWeight_sum δ))
  have he : (∫ x : E3, ‖angularTransverse x (ATK.LigacaoNS.e 2)‖^2/(‖x‖^2+δ)^3) =
       (∫ x,F 0 x)+(∫ x,F 1 x) := by
    rw [←integral_add (hI 0) (hI 1)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [basis_e2_transverse_sq]
    unfold F rationalCoordWeight
    ring
  have h01 := rationalCoordWeight_equal δ 0 1
  have h02 := rationalCoordWeight_equal δ 0 2
  change (∫ x,F 0 x)=∫ x,F 1 x at h01
  change (∫ x,F 0 x)=∫ x,F 2 x at h02
  rw [radialRational3D_integral hδ] at hsum
  rw [he]
  have heq : (2/3:ℝ)*(3*π^2/(4*sqrt δ))=π^2/(2*sqrt δ) := by ring
  rw [←heq]
  linarith

theorem transverse_radial_integrable {δ : ℝ} (hδ : 0<δ) (ξ : E3) :
    Integrable (fun x : E3 => ‖angularTransverse x ξ‖^2/(‖x‖^2+δ)^3) := by
  have hm : Measurable (fun x : E3 => ‖angularTransverse x ξ‖^2/(‖x‖^2+δ)^3) := by
    unfold angularTransverse; fun_prop
  apply (radialRational3D_integrable hδ).mono' hm.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (by positivity)]
  unfold radialRational3D
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (angularTransverse_norm_le _ _) 2) (by positivity)

theorem transverse_radial_integral {δ : ℝ} (hδ : 0<δ) {ξ : E3} (hξ : ξ≠0) :
    (∫ x : E3, ‖angularTransverse x ξ‖^2/(‖x‖^2+δ)^3) =
      π^2/(2*sqrt δ) := by
  have hnorm : ‖ξ‖=‖‖ξ‖ • (ATK.LigacaoNS.e 2)‖ := by
    rw [norm_smul,basis_e2_norm,Real.norm_of_nonneg (norm_nonneg ξ),mul_one]
  obtain ⟨U,hU⟩ := equal_norm_direction_rotation ξ (‖ξ‖ • ATK.LigacaoNS.e 2) hnorm
  have h := U.measurePreserving.integral_comp U.toMeasurableEquiv.measurableEmbedding
    (fun x : E3 => ‖angularTransverse x (ATK.LigacaoNS.e 2)‖^2/(‖x‖^2+δ)^3)
  have hproj (x : E3) : angularTransverse (U x) (ATK.LigacaoNS.e 2) = U (angularTransverse x ξ) := by
    rw [←angularTransverse_scale_dir (U x) (ATK.LigacaoNS.e 2) ‖ξ‖ (norm_ne_zero_iff.mpr hξ),←hU,angularTransverse_rotate]
  simp_rw [hproj,U.norm_map] at h
  rw [h,basis_transverse_radial_integral hδ]

#print axioms equal_norm_direction_rotation
#print axioms angularTransverse_rotate
#print axioms angularTransverse_scale_dir
#print axioms rationalCoordWeight_equal
#print axioms transverse_radial_integral


noncomputable def angularBeta (t : ℝ) : ℝ := t/sqrt (t*(1-t))

theorem angularBeta_complex (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    (t:ℂ)^((3/2:ℂ)-1)*(1-(t:ℂ))^((1/2:ℂ)-1) = (angularBeta t:ℂ) := by
  have ht0 : 0<t := ht.1
  have ht1 : 0<1-t := by linarith [ht.2]
  rw [show (3/2:ℂ)-1=(↑(1/2:ℝ):ℂ) by norm_num,
    show (1/2:ℂ)-1=(↑(-(1/2:ℝ)):ℂ) by norm_num,
    ←Complex.ofReal_cpow ht0.le,show (1:ℂ)-(t:ℂ)=(↑(1-t:ℝ):ℂ) by push_cast; ring,←Complex.ofReal_cpow ht1.le,
    ←Complex.ofReal_mul]
  apply Complex.ofReal_inj.mpr
  rw [Real.rpow_neg ht1.le,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow]
  unfold angularBeta
  rw [Real.sqrt_mul ht0.le]
  field_simp [Real.sqrt_ne_zero'.mpr ht0,Real.sqrt_ne_zero'.mpr ht1]
  nlinarith [Real.sq_sqrt ht0.le]

theorem angularBeta_integrable : IntegrableOn angularBeta (Ioo (0:ℝ) 1) := by
  have h := Complex.betaIntegral_convergent (u:=(3/2:ℂ)) (v:=(1/2:ℂ)) (by norm_num) (by norm_num)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1)).mp h
  have hi' := (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mpr hi
  have hn : IntegrableOn (fun t : ℝ => ‖(t:ℂ)^((3/2:ℂ)-1)*(1-(t:ℂ))^((1/2:ℂ)-1)‖) (Ioo (0:ℝ) 1) := hi'.norm
  apply hn.congr_fun _ measurableSet_Ioo
  intro t ht
  change ‖(t:ℂ)^((3/2:ℂ)-1)*(1-(t:ℂ))^((1/2:ℂ)-1)‖ = angularBeta t
  rw [angularBeta_complex t ht,Complex.norm_real,Real.norm_of_nonneg]
  unfold angularBeta
  exact div_nonneg ht.1.le (Real.sqrt_nonneg _)

theorem angularBeta_integral : (∫ t in Ioo (0:ℝ) 1, angularBeta t)=π/2 := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (3/2:ℂ) (1/2:ℂ) (by norm_num) (by norm_num)
  unfold Complex.betaIntegral at h
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo] at h
  have he : (∫ t in Ioo (0:ℝ) 1, (t:ℂ)^((3/2:ℂ)-1)*(1-(t:ℂ))^((1/2:ℂ)-1)) =
      (↑(∫ t in Ioo (0:ℝ) 1, angularBeta t : ℝ):ℂ) := by
    calc
      _ = ∫ t in Ioo (0:ℝ) 1, (angularBeta t:ℂ) := setIntegral_congr_fun measurableSet_Ioo angularBeta_complex
      _ = _ := by
        change (∫ t in Ioo (0:ℝ) 1, Complex.ofRealLI (angularBeta t)) = Complex.ofRealLI (∫ t in Ioo (0:ℝ) 1, angularBeta t)
        exact Complex.ofRealLI.integral_comp_comm _
  rw [he] at h
  have hg : Complex.Gamma (3/2:ℂ) = (1/2:ℂ)*Complex.Gamma (1/2:ℂ) := by
    convert Complex.Gamma_add_one (1/2:ℂ) (by norm_num) using 1 <;> norm_num
  have hg2 : Complex.Gamma ((3/2:ℂ)+(1/2:ℂ))=1 := by
    norm_num
  have hg1 : Complex.Gamma (1/2:ℂ) = (sqrt π:ℝ) := by
    rw [show (1/2:ℂ)=(↑(1/2:ℝ):ℂ) by norm_num,Complex.Gamma_ofReal,Real.Gamma_one_half_eq]
  rw [hg,hg2,hg1,div_one] at h
  have hsq : ((sqrt π:ℝ):ℂ)^2=(π:ℂ) := by exact_mod_cast Real.sq_sqrt Real.pi_nonneg
  have h' : (↑(∫ t in Ioo (0:ℝ) 1, angularBeta t : ℝ):ℂ) = (π:ℂ)/2 := by
    calc
      _ = (1/2:ℂ)*(↑(sqrt π):ℂ)^2 := by rw [h]; ring
      _ = _ := by rw [hsq]; ring
  exact_mod_cast h'

#print axioms angularBeta_complex
#print axioms angularBeta_integrable
#print axioms angularBeta_integral


theorem angularTransverse_sub_parallel (x ξ : E3) (a : ℝ) :
    angularTransverse (x-a • ξ) ξ=angularTransverse x ξ := by
  by_cases hz : ξ=0
  · simp [hz,angularTransverse_zero]
  have hnorm : ‖ξ‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  unfold angularTransverse
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have h : (⟪x,ξ⟫-a*‖ξ‖^2)/‖ξ‖^2=⟪x,ξ⟫/‖ξ‖^2-a := by field_simp
  rw [h,sub_smul]
  abel

theorem feynman_complete_square (ξ η : E3) (t : ℝ) :
    t*‖η‖^2+(1-t)*‖ξ-η‖^2 =
      ‖η-(1-t) • ξ‖^2+t*(1-t)*‖ξ‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_comm η ξ]
  ring

/-- This is sin²θ/(|η|²|ξ-η|²) represented by the transverse vector
instead of an undefined angle at a zero frequency. -/
noncomputable def angularRiesz (ξ η : E3) : ℝ :=
  ‖angularTransverse η ξ‖^2/(‖η‖^4*‖ξ-η‖^2)

noncomputable def feynmanAngular (ξ : E3) (t : ℝ) (η : E3) : ℝ :=
  2*t*‖angularTransverse η ξ‖^2/(t*‖η‖^2+(1-t)*‖ξ-η‖^2)^3

theorem feynmanAngular_measurable (ξ : E3) :
    Measurable (Function.uncurry (feynmanAngular ξ)) := by
  unfold feynmanAngular angularTransverse Function.uncurry
  fun_prop

theorem feynmanAngular_nonneg (ξ : E3) (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) (η : E3) :
    0≤feynmanAngular ξ t η := by
  have ht0 : 0≤t := ht.1.le
  have ht1 : 0≤1-t := sub_nonneg.mpr ht.2.le
  unfold feynmanAngular
  positivity

theorem feynmanAngular_shift (ξ η : E3) (t : ℝ) :
    feynmanAngular ξ t η =
      2*t*(‖angularTransverse (η-(1-t) • ξ) ξ‖^2/(‖η-(1-t) • ξ‖^2+t*(1-t)*‖ξ‖^2)^3) := by
  unfold feynmanAngular
  rw [angularTransverse_sub_parallel,feynman_complete_square]
  ring

theorem feynmanAngular_slice_integrable {ξ : E3} (hξ : ξ≠0) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    Integrable (feynmanAngular ξ t) := by
  have ht1 : 0<1-t := by linarith [ht.2]
  have hd : 0<t*(1-t)*‖ξ‖^2 := by positivity [ht.1, norm_pos_iff.mpr hξ]
  have h := ((transverse_radial_integrable hd ξ).comp_sub_right ((1-t) • ξ)).const_mul (2*t)
  apply h.congr
  filter_upwards [] with η
  exact (feynmanAngular_shift ξ η t).symm

theorem feynmanAngular_slice_integral {ξ : E3} (hξ : ξ≠0) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    (∫ η : E3, feynmanAngular ξ t η) = (π^2/‖ξ‖)*angularBeta t := by
  have ht1 : 0<1-t := by linarith [ht.2]
  have hnorm : 0<‖ξ‖ := norm_pos_iff.mpr hξ
  have hd : 0<t*(1-t)*‖ξ‖^2 := by positivity [ht.1]
  simp_rw [feynmanAngular_shift ξ]
  rw [integral_const_mul]
  have hs := integral_sub_right_eq_self (μ:=volume) (fun η : E3 => ‖angularTransverse η ξ‖^2/(‖η‖^2+t*(1-t)*‖ξ‖^2)^3) ((1-t) • ξ)
  rw [hs,transverse_radial_integral hd hξ]
  rw [Real.sqrt_mul (show 0≤t*(1-t) by positivity [ht.1]), Real.sqrt_sq_eq_abs, abs_of_nonneg hnorm.le]
  unfold angularBeta
  ring

theorem feynmanAngular_pointwise {ξ η : E3} (hη : η≠0) (hηξ : η≠ξ) :
    (∫ t in Ioo (0:ℝ) 1, feynmanAngular ξ t η) = angularRiesz ξ η := by
  have ha : 0<‖η‖^2 := by positivity [norm_pos_iff.mpr hη]
  have hb : 0<‖ξ-η‖^2 := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hηξ))]
  have h := feynman_sq_left ha hb
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo] at h
  unfold angularRiesz
  calc
    _ = ‖angularTransverse η ξ‖^2 * (∫ t in Ioo (0:ℝ) 1, 2*t/(t*‖η‖^2+(1-t)*‖ξ-η‖^2)^3) := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t _
      unfold feynmanAngular
      ring
    _ = _ := by rw [←h]; ring

theorem feynmanAngular_product_integrable {ξ : E3} (hξ : ξ≠0) :
    Integrable (Function.uncurry (feynmanAngular ξ)) ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
  apply (integrable_prod_iff (feynmanAngular_measurable ξ).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact feynmanAngular_slice_integrable hξ ht
  · apply (angularBeta_integrable.const_mul (π^2/‖ξ‖)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change (π^2/‖ξ‖)*angularBeta t = _
    rw [←feynmanAngular_slice_integral hξ ht]
    apply integral_congr_ae
    filter_upwards [] with η
    exact (Real.norm_of_nonneg (feynmanAngular_nonneg ξ t ht η)).symm

theorem angularRiesz_ae_feynman (ξ : E3) :
    angularRiesz ξ =ᵐ[volume] (fun η => ∫ t in Ioo (0:ℝ) 1, feynmanAngular ξ t η) := by
  have h0 : ∀ᵐ η : E3 ∂volume, η≠0 := by
    rw [ae_iff]
    simp [measure_singleton]
  have h1 : ∀ᵐ η : E3 ∂volume, η≠ξ := by
    rw [ae_iff]
    simp [measure_singleton]
  filter_upwards [h0,h1] with η hη hηξ
  exact (feynmanAngular_pointwise hη hηξ).symm

theorem angularRiesz_integrable {ξ : E3} (hξ : ξ≠0) : Integrable (angularRiesz ξ) :=
  (feynmanAngular_product_integrable hξ).integral_prod_right.congr (angularRiesz_ae_feynman ξ).symm

theorem angularRiesz_integral {ξ : E3} (hξ : ξ≠0) :
    (∫ η : E3, angularRiesz ξ η) = π^3/(2*‖ξ‖) := by
  rw [integral_congr_ae (angularRiesz_ae_feynman ξ)]
  rw [←integral_integral_swap (feynmanAngular_product_integrable hξ)]
  calc
    _ = ∫ t in Ioo (0:ℝ) 1, (π^2/‖ξ‖)*angularBeta t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact feynmanAngular_slice_integral hξ ht
    _ = _ := by rw [integral_const_mul,angularBeta_integral]; ring

#print axioms angularTransverse_sub_parallel
#print axioms feynman_complete_square
#print axioms feynmanAngular_slice_integral
#print axioms feynmanAngular_pointwise
#print axioms feynmanAngular_product_integrable
#print axioms angularRiesz_integrable
#print axioms angularRiesz_integral


/-- Kernel for the actual nonlinear integrand, before dividing by the
output frequency. Both singular points are exact typed zero projections. -/
noncomputable def angularKernel (ξ η : E3) : ℝ :=
  ‖angularTransverse ξ (ξ-η)‖^2/(‖ξ-η‖^2*‖η‖^2)

theorem angularKernel_eq_riesz {ξ : E3} (hξ : ξ≠0) (η : E3) :
    angularKernel ξ η = ‖ξ‖^2*angularRiesz ξ (ξ-η) := by
  by_cases hη : η=ξ
  · subst η
    simp [angularKernel,angularRiesz,angularTransverse_zero]
  by_cases hz : η=0
  · simp [hz,angularKernel,angularRiesz]
  have hn : ‖ξ‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)
  have hm : ‖ξ-η‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hη)))
  have hk : ‖η‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  unfold angularKernel angularRiesz
  rw [angularTransverse_norm_sq,angularTransverse_norm_sq,real_inner_comm (ξ-η) ξ]
  have he : ξ-(ξ-η)=η := by abel
  rw [he]
  have hn0 : ‖ξ‖≠0 := norm_ne_zero_iff.mpr hξ
  have hm0 : ‖ξ-η‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hη))
  have hk0 : ‖η‖≠0 := norm_ne_zero_iff.mpr hz
  field_simp [hn0,hm0,hk0]

theorem angularKernel_integrable {ξ : E3} (hξ : ξ≠0) : Integrable (angularKernel ξ) := by
  change Integrable (fun η => angularKernel ξ η)
  simp_rw [angularKernel_eq_riesz hξ]
  exact ((angularRiesz_integrable hξ).comp_sub_left ξ).const_mul _

theorem angularKernel_integral {ξ : E3} (hξ : ξ≠0) :
    (∫ η,angularKernel ξ η)=π^3/2*‖ξ‖ := by
  simp_rw [angularKernel_eq_riesz hξ]
  rw [integral_const_mul,integral_sub_left_eq_self,angularRiesz_integral hξ]
  have hn : ‖ξ‖≠0 := norm_ne_zero_iff.mpr hξ
  field_simp

noncomputable def criticalEnergyDensity (f : E3 → C3) (ξ : E3) : ℝ :=
  ‖ξ‖^2*‖f ξ‖^2

noncomputable def criticalConvolution (f : E3 → C3) (ξ : E3) : ℝ :=
  ∫ η,criticalEnergyDensity f (ξ-η)*criticalEnergyDensity f η

theorem criticalEnergyDensity_nonneg (f : E3 → C3) (ξ : E3) : 0≤criticalEnergyDensity f ξ := by
  unfold criticalEnergyDensity; positivity

theorem criticalEnergyDensity_integrable {f : E3 → C3} (hf : Continuous f) {C : ℝ}
    (hC : Cota 4 C f) : Integrable (criticalEnergyDensity f) := by
  change Integrable (fun ξ => ‖ξ‖^2*‖f ξ‖^2)
  simpa using integrable_Q (k:=1) (by norm_num) hf hC

theorem criticalConvolution_slice_integrable {f : E3 → C3} (hf : Continuous f) {C : ℝ}
    (hC : Cota 4 C f) (ξ : E3) :
    Integrable (fun η => criticalEnergyDensity f (ξ-η)*criticalEnergyDensity f η) := by
  have hg := criticalEnergyDensity_integrable hf hC
  have hgc : Continuous (criticalEnergyDensity f) := by unfold criticalEnergyDensity; fun_prop
  have hb (η : E3) : criticalEnergyDensity f η≤C^2 := by
    have hh := bound_Q (k:=1) (by norm_num) hC η
    have hi : ((1+‖η‖)^4)⁻¹≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg η]))
    change criticalEnergyDensity f η≤_ at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg C)])
  apply (hg.const_mul (C^2)).mono' ((hgc.comp (continuous_const.sub continuous_id)).mul hgc).aestronglyMeasurable
  filter_upwards [] with η
  change ‖criticalEnergyDensity f (ξ-η)*criticalEnergyDensity f η‖ ≤ C^2*criticalEnergyDensity f η
  rw [Real.norm_of_nonneg (mul_nonneg (criticalEnergyDensity_nonneg _ _) (criticalEnergyDensity_nonneg _ _))]
  exact mul_le_mul_of_nonneg_right (hb _) (criticalEnergyDensity_nonneg _ _)

theorem criticalConvolution_nonneg (f : E3 → C3) (ξ : E3) : 0≤criticalConvolution f ξ :=
  integral_nonneg fun η => mul_nonneg (criticalEnergyDensity_nonneg _ _) (criticalEnergyDensity_nonneg _ _)

theorem angularConvolution_sq_le {f : E3 → C3} (hf : Continuous f) {C : ℝ}
    (hC : Cota 4 C f) (ξ : E3) :
    (angularConvolution f ξ)^2 ≤ (π^3/2*‖ξ‖)*criticalConvolution f ξ := by
  by_cases hξ : ξ=0
  · subst ξ
    simp [angularConvolution,angularTransverse]
  have hA : 0<π^3/2*‖ξ‖ := by positivity [norm_pos_iff.mpr hξ]
  have hB := criticalConvolution_nonneg f ξ
  have hx : 0≤angularConvolution f ξ := integral_nonneg fun _ => by positivity
  apply sq_le_of_forall hx hA hB
  intro μ hμ
  let F := fun η => (μ*angularKernel ξ η+criticalEnergyDensity f (ξ-η)*criticalEnergyDensity f η/μ)/2
  have hFi : Integrable F := ((angularKernel_integrable hξ).const_mul μ |>.add
    ((criticalConvolution_slice_integrable hf hC ξ).div_const μ)).div_const 2
  have hη0 : ∀ᵐ η : E3 ∂volume, η≠0 := by rw [ae_iff]; simp [measure_singleton]
  have hη1 : ∀ᵐ η : E3 ∂volume, η≠ξ := by rw [ae_iff]; simp [measure_singleton]
  have hpoint : ∀ᵐ η : E3 ∂volume,
      ‖angularTransverse ξ (ξ-η)‖*‖f (ξ-η)‖*‖f η‖ ≤ F η := by
    filter_upwards [hη0,hη1] with η hη0 hη1
    let u := ‖angularTransverse ξ (ξ-η)‖/(‖ξ-η‖*‖η‖)
    let w := ‖ξ-η‖*‖η‖*‖f (ξ-η)‖*‖f η‖
    have hη : ‖η‖≠0 := norm_ne_zero_iff.mpr hη0
    have hα : ‖ξ-η‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hη1))
    have hu : u^2=angularKernel ξ η := by unfold u angularKernel; rw [div_pow,mul_pow]
    have hw : w^2=criticalEnergyDensity f (ξ-η)*criticalEnergyDensity f η := by
      unfold w criticalEnergyDensity; ring
    have he : u*w = ‖angularTransverse ξ (ξ-η)‖*‖f (ξ-η)‖*‖f η‖ := by
      unfold u w
      field_simp
    rw [←he]
    exact (amgm u w hμ).trans_eq (by unfold F; rw [hu,hw])
  have hi := integral_mono_ae (angularConvolution_integrable hf hC ξ) hFi hpoint
  unfold angularConvolution
  calc
    _ ≤ ∫ η, F η := hi
    _ = _ := by
      unfold F
      rw [integral_div,integral_add ((angularKernel_integrable hξ).const_mul μ)
        ((criticalConvolution_slice_integrable hf hC ξ).div_const μ),integral_const_mul,integral_div,angularKernel_integral hξ]
      rfl

#print axioms angularKernel_eq_riesz
#print axioms angularKernel_integrable
#print axioms angularKernel_integral
#print axioms criticalConvolution_slice_integrable
#print axioms angularConvolution_sq_le


noncomputable def momentPower (n : ℕ) (f : E3 → C3) : ℝ :=
  ∫ ξ,‖ξ‖^n*‖f ξ‖^2

theorem momentPower_nonneg (n : ℕ) (f : E3 → C3) : 0≤momentPower n f :=
  integral_nonneg fun _ => by positivity

theorem momentPower_integrable {f : E3 → C3} (hf : Continuous f) {C : ℝ} (n : ℕ)
    (hC : Cota (n+2) C f) :
    Integrable (fun ξ => ‖ξ‖^n*‖f ξ‖^2) := by
  have h0 := integrable_Q (m:=n+2) (k:=0) (by omega) hf hC
  have hn := integrable_Q (m:=n+2) (k:=n) (by omega) hf hC
  have hc : Continuous (fun ξ => ‖ξ‖^n*‖f ξ‖^2) := by fun_prop
  apply (h0.add hn).mono' hc.aestronglyMeasurable
  filter_upwards [] with ξ
  change ‖‖ξ‖^n*‖f ξ‖^2‖ ≤ ‖ξ‖^(2*0)*‖f ξ‖^2+‖ξ‖^(2*n)*‖f ξ‖^2
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : ‖ξ‖^n≤1+‖ξ‖^(2*n) := by
    by_cases h : ‖ξ‖≤1
    · have hh := pow_le_one₀ (n:=n) (norm_nonneg ξ) h
      linarith [hh,pow_nonneg (norm_nonneg ξ) (2*n)]
    · have hh := pow_le_pow_right₀ (le_of_not_ge h) (show n≤2*n by omega)
      linarith [hh]
  calc
    _ ≤ (1+‖ξ‖^(2*n))*‖f ξ‖^2 := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by norm_num; ring

theorem momentPower_even (k : ℕ) (f : E3 → C3) : momentPower (2*k) f=Q k f := rfl

theorem criticalDensity_total (f : E3 → C3) : (∫ ξ,criticalEnergyDensity f ξ)=Q 1 f := by
  unfold criticalEnergyDensity Q
  norm_num

theorem criticalConvolution_eq_convolution (f : E3 → C3) :
    criticalConvolution f = convolution (criticalEnergyDensity f) (criticalEnergyDensity f)
     (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext ξ
  unfold criticalConvolution
  rw [convolution_def]
  simp_rw [ContinuousLinearMap.mul_apply']
  apply integral_congr_ae
  filter_upwards [] with η
  ring

theorem criticalConvolution_integrable {f : E3 → C3} (hf : Continuous f) {C : ℝ}
    (hC : Cota 4 C f) : Integrable (criticalConvolution f) := by
  rw [criticalConvolution_eq_convolution]
  exact (criticalEnergyDensity_integrable hf hC).integrable_convolution _ (criticalEnergyDensity_integrable hf hC)

theorem criticalConvolution_total {f : E3 → C3} (hf : Continuous f) {C : ℝ}
    (hC : Cota 4 C f) :
    (∫ ξ,criticalConvolution f ξ)=(Q 1 f)^2 := by
  rw [criticalConvolution_eq_convolution,integral_convolution _ (criticalEnergyDensity_integrable hf hC)
    (criticalEnergyDensity_integrable hf hC)]
  rw [criticalDensity_total]
  simp [pow_two, ContinuousLinearMap.mul_apply']

/-- Squared integral Cauchy bound, including genuinely null A and B
rather than dividing by a zero factor. -/
theorem sq_le_of_forall_nonneg {x A B : ℝ} (hx : 0≤x) (hA : 0≤A) (hB : 0≤B)
    (h : ∀ μ>0, x≤(μ*A+B/μ)/2) : x^2≤A*B := by
  by_cases hAp : 0<A
  · exact sq_le_of_forall hx hAp hB h
  have hAz : A=0 := by linarith
  rw [hAz,zero_mul]
  by_contra hx'
  have hp : 0<x := by
    rcases hx.eq_or_lt with h0 | h0
    · subst x; simp at hx'
    · exact h0
  let μ := (B+1)/x
  have hμ : 0<μ := by dsimp [μ]; positivity
  have hh := h μ hμ
  rw [hAz,mul_zero,zero_add] at hh
  have hh' : x*2*μ≤B := by
    have h2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hh
    exact (le_div_iff₀ hμ).mp h2
  dsimp [μ] at hh'
  have hh'' : x*2*((B+1)/x)=2*(B+1) := by field_simp
  rw [hh''] at hh'
  linarith

theorem le_amgm_of_sq_le {x A B μ : ℝ} (hx : 0≤x) (hA : 0≤A) (hB : 0≤B) (hμ : 0<μ)
    (h : x^2≤A*B) : x≤(μ*A+B/μ)/2 := by
  have hh : 0≤(μ*A-B/μ)^2 := sq_nonneg _
  have hineq : ((μ*A+B/μ)/2)^2 ≥ A*B := by
    have he : ((μ*A+B/μ)/2)^2-A*B=(μ*A-B/μ)^2/4 := by field_simp; ring
    linarith
  have hn : 0≤(μ*A+B/μ)/2 := by positivity
  nlinarith

theorem integral_sq_le_product {F A B : E3 → ℝ} (hF : Measurable F)
    (hA : Integrable A) (hB : Integrable B)
    (hnF : ∀ ξ, 0≤F ξ) (hnA : ∀ ξ, 0≤A ξ) (hnB : ∀ ξ, 0≤B ξ)
    (hsq : ∀ ξ, (F ξ)^2≤A ξ*B ξ) :
    Integrable F ∧ (∫ ξ,F ξ)^2≤(∫ ξ,A ξ)*(∫ ξ,B ξ) := by
  have hFi : Integrable F := by
    apply ((hA.add hB).div_const 2).mono' hF.aestronglyMeasurable
    filter_upwards [] with ξ
    change ‖F ξ‖ ≤ (A ξ+B ξ)/2
    rw [Real.norm_of_nonneg (hnF ξ)]
    simpa using le_amgm_of_sq_le (hnF ξ) (hnA ξ) (hnB ξ) (by norm_num : (0:ℝ)<1) (hsq ξ)
  refine ⟨hFi,?_⟩
  apply sq_le_of_forall_nonneg (integral_nonneg hnF) (integral_nonneg hnA) (integral_nonneg hnB)
  intro μ hμ
  have hi := ((hA.const_mul μ).add (hB.div_const μ)).div_const 2
  have hp := integral_mono hFi hi (fun ξ => le_amgm_of_sq_le (hnF ξ) (hnA ξ) (hnB ξ) hμ (hsq ξ))
  rw [integral_div] at hp
  change (∫ ξ,F ξ) ≤ (∫ x,μ*A x+B x/μ)/2 at hp
  rw [integral_add (hA.const_mul μ) (hB.div_const μ),integral_const_mul,integral_div] at hp
  exact hp

theorem critical_interpolation {f : E3 → C3} (hf : Continuous f) {C₁ C₃ : ℝ}
    (h1 : Cota 3 C₁ f) (h3 : Cota 5 C₃ f) :
    (Q 1 f)^2≤momentPower 1 f*momentPower 3 f := by
  have hm : Measurable (criticalEnergyDensity f) := by unfold criticalEnergyDensity; fun_prop
  have h := integral_sq_le_product hm (momentPower_integrable hf 1 h1) (momentPower_integrable hf 3 h3)
    (criticalEnergyDensity_nonneg f) (fun _ => by positivity) (fun _ => by positivity)
    (fun ξ => by unfold criticalEnergyDensity; ring_nf; rfl)
  have hp := h.2
  rw [criticalDensity_total] at hp
  exact hp

theorem continuous_Bq_slice {f : E3 → C3} (hf : Continuous f) {C : ℝ} (hC : Cota 4 C f) :
    Continuous (Bq f) := by
  have h : Continuous (fun p : E3 × ℝ => Bq f p.1) := by
    exact continuous_Bq_param (v:=fun p : E3 × ℝ => f p.1) (hf.comp continuous_fst) (fun _ => hC)
  have h' := h.comp (continuous_id.prodMk (continuous_const (y:=(0:ℝ))))
  exact h'

theorem norm_Bq_sq_angular {f : E3 → C3} (hf : Continuous f) {C : ℝ}
    (hC : Cota 4 C f) (hd : ∀ ξ, ip ξ (f ξ)=0) (ξ : E3) :
    ‖Bq f ξ‖^2≤2*π^5*‖ξ‖*criticalConvolution f ξ := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_Bq_le_angular hf hC hd ξ) 2
  have h2 := angularConvolution_sq_le hf hC ξ
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤(2*π)^2 by positivity)
  nlinarith [h1,h3]

/-- Sharp angular critical nonlinear pairing on the real Fourier model.
All integrals and convolution constants are fixed, with no Sobolev premise. -/
theorem critical_nonlinear_pairing {f : E3 → C3} (hf : Continuous f)
    {C₄ C₅ : ℝ} (h4 : Cota 4 C₄ f) (h5 : Cota 5 C₅ f)
    (hd : ∀ ξ, ip ξ (f ξ)=0) :
    (∫ ξ, ‖ξ‖*‖f ξ‖*‖Bq f ξ‖)^2≤
      2*π^5*momentPower 3 f*(Q 1 f)^2 := by
  have hF : Measurable (fun ξ => ‖ξ‖*‖f ξ‖*‖Bq f ξ‖) :=
    ((continuous_norm.mul hf.norm).mul (continuous_Bq_slice hf h4).norm).measurable
  have hB := (criticalConvolution_integrable hf h4).const_mul (2*π^5)
  have h := integral_sq_le_product hF (momentPower_integrable hf 3 h5) hB
    (fun _ => by positivity) (fun _ => by positivity)
    (fun ξ => mul_nonneg (by positivity) (criticalConvolution_nonneg f ξ))
    (fun ξ => by
      have hh := mul_le_mul_of_nonneg_left (norm_Bq_sq_angular hf h4 hd ξ)
        (show 0≤‖ξ‖^2*‖f ξ‖^2 by positivity)
      nlinarith only [hh])
  have hp := h.2
  rw [integral_const_mul,criticalConvolution_total hf h4] at hp
  unfold momentPower
  nlinarith only [hp]

#print axioms momentPower_integrable
#print axioms criticalConvolution_total
#print axioms sq_le_of_forall_nonneg
#print axioms integral_sq_le_product
#print axioms critical_interpolation
#print axioms norm_Bq_sq_angular
#print axioms critical_nonlinear_pairing


noncomputable def weightedCriticalDensity (f : E3 → C3) (ξ : E3) : ℝ :=
  ‖ξ‖*criticalEnergyDensity f ξ

theorem weightedCriticalDensity_integrable {f : E3 → C3} (hf : Continuous f) {C : ℝ}
    (hC : Cota 5 C f) : Integrable (weightedCriticalDensity f) := by
  have h := momentPower_integrable hf 3 hC
  apply h.congr
  filter_upwards [] with ξ
  unfold weightedCriticalDensity criticalEnergyDensity
  ring

theorem weightedCriticalDensity_total (f : E3 → C3) :
    (∫ ξ,weightedCriticalDensity f ξ)=momentPower 3 f := by
  apply integral_congr_ae
  filter_upwards [] with ξ
  unfold weightedCriticalDensity criticalEnergyDensity
  ring

theorem criticalDensity_bound {f : E3 → C3} {C : ℝ} (hC : Cota 4 C f) (ξ : E3) :
    criticalEnergyDensity f ξ≤C^2 := by
  have hh := bound_Q (k:=1) (by norm_num) hC ξ
  have hi : ((1+‖ξ‖)^4)⁻¹≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg ξ]))
  change criticalEnergyDensity f ξ≤_ at hh
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg C)])

theorem weightedCriticalConvolution_bound {f : E3 → C3} (hf : Continuous f)
    {C₄ C₅ : ℝ} (h4 : Cota 4 C₄ f) (h5 : Cota 5 C₅ f) (ξ : E3) :
    ‖ξ‖*criticalConvolution f ξ ≤
      convolution (criticalEnergyDensity f) (weightedCriticalDensity f) (ContinuousLinearMap.mul ℝ ℝ) volume ξ+
      convolution (weightedCriticalDensity f) (criticalEnergyDensity f) (ContinuousLinearMap.mul ℝ ℝ) volume ξ := by
  let g := criticalEnergyDensity f
  let w := weightedCriticalDensity f
  have hg := criticalEnergyDensity_integrable hf h4
  have hw := weightedCriticalDensity_integrable hf h5
  have hgc : Continuous g := by unfold g criticalEnergyDensity; fun_prop
  have hwc : Continuous w := by unfold w weightedCriticalDensity criticalEnergyDensity; fun_prop
  have hg0 (x : E3) : 0≤g x := criticalEnergyDensity_nonneg f x
  have hw0 (x : E3) : 0≤w x := mul_nonneg (norm_nonneg x) (hg0 x)
  have hbc := criticalConvolution_slice_integrable hf h4 ξ
  have hI₁ : Integrable (fun η => g η*w (ξ-η)) := by
    apply ((hw.comp_sub_left ξ).const_mul (C₄^2)).mono'
      (hgc.mul (hwc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    filter_upwards [] with η
    change ‖g η*w (ξ-η)‖ ≤ C₄^2*w (ξ-η)
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 _) (hw0 _))]
    exact mul_le_mul_of_nonneg_right (criticalDensity_bound h4 _) (hw0 _)
  have hI₂ : Integrable (fun η => w η*g (ξ-η)) := by
    apply (hw.const_mul (C₄^2)).mono'
      (hwc.mul (hgc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    filter_upwards [] with η
    change ‖w η*g (ξ-η)‖ ≤ C₄^2*w η
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 _) (hg0 _))]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (criticalDensity_bound h4 (ξ-η)) (hw0 η)
  unfold criticalConvolution
  rw [←integral_const_mul,convolution_def,convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [←integral_add hI₁ hI₂]
  apply integral_mono (hbc.const_mul ‖ξ‖) (hI₁.add hI₂)
  intro η
  change ‖ξ‖*(g (ξ-η)*g η) ≤ g η*w (ξ-η)+w η*g (ξ-η)
  have hn : ‖ξ‖≤‖ξ-η‖+‖η‖ := by
    calc ‖ξ‖=‖(ξ-η)+η‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
  calc
    _ ≤ (‖ξ-η‖+‖η‖)*(g (ξ-η)*g η) := mul_le_mul_of_nonneg_right hn (mul_nonneg (hg0 _) (hg0 _))
    _ = _ := by unfold w weightedCriticalDensity; change _ = g η*(‖ξ-η‖*g (ξ-η))+(‖η‖*g η)*g (ξ-η); ring

theorem weightedCriticalConvolution_integrable {f : E3 → C3} (hf : Continuous f)
    {C₄ C₅ : ℝ} (h4 : Cota 4 C₄ f) (h5 : Cota 5 C₅ f) :
    Integrable (fun ξ => ‖ξ‖*criticalConvolution f ξ) := by
  have hg := criticalEnergyDensity_integrable hf h4
  have hw := weightedCriticalDensity_integrable hf h5
  have h1 := hg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hw
  have h2 := hw.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg
  have hm := (criticalConvolution_integrable hf h4).aestronglyMeasurable
  apply (h1.add h2).mono' (continuous_norm.aestronglyMeasurable.mul hm)
  filter_upwards [] with ξ
  change ‖‖ξ‖*criticalConvolution f ξ‖ ≤ convolution (criticalEnergyDensity f) (weightedCriticalDensity f) (ContinuousLinearMap.mul ℝ ℝ) volume ξ+convolution (weightedCriticalDensity f) (criticalEnergyDensity f) (ContinuousLinearMap.mul ℝ ℝ) volume ξ
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (criticalConvolution_nonneg _ _))]
  exact weightedCriticalConvolution_bound hf h4 h5 ξ

theorem weightedCriticalConvolution_total {f : E3 → C3} (hf : Continuous f)
    {C₄ C₅ : ℝ} (h4 : Cota 4 C₄ f) (h5 : Cota 5 C₅ f) :
    (∫ ξ,‖ξ‖*criticalConvolution f ξ)≤2*Q 1 f*momentPower 3 f := by
  have hg := criticalEnergyDensity_integrable hf h4
  have hw := weightedCriticalDensity_integrable hf h5
  have h1 := hg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hw
  have h2 := hw.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg
  have h := integral_mono (weightedCriticalConvolution_integrable hf h4 h5) (h1.add h2)
    (weightedCriticalConvolution_bound hf h4 h5)
  change _ ≤ (∫ ξ, convolution (criticalEnergyDensity f) (weightedCriticalDensity f) (ContinuousLinearMap.mul ℝ ℝ) volume ξ+
    convolution (weightedCriticalDensity f) (criticalEnergyDensity f) (ContinuousLinearMap.mul ℝ ℝ) volume ξ) at h
  rw [integral_add h1 h2,integral_convolution _ hg hw,integral_convolution _ hw hg,
    criticalDensity_total,weightedCriticalDensity_total] at h
  simp only [ContinuousLinearMap.mul_apply'] at h
  linarith

theorem angular_enstrophy_pairing {f : E3 → C3} (hf : Continuous f)
    {C₄ C₅ C₆ : ℝ} (h4 : Cota 4 C₄ f) (h5 : Cota 5 C₅ f) (h6 : Cota 6 C₆ f)
    (hd : ∀ ξ, ip ξ (f ξ)=0) :
    (∫ ξ, ‖ξ‖^2*‖f ξ‖*‖Bq f ξ‖)^2≤4*π^5*Q 2 f*Q 1 f*momentPower 3 f := by
  have hF : Measurable (fun ξ => ‖ξ‖^2*‖f ξ‖*‖Bq f ξ‖) :=
    (((continuous_norm.pow 2).mul hf.norm).mul (continuous_Bq_slice hf h4).norm).measurable
  have hB := (weightedCriticalConvolution_integrable hf h4 h5).const_mul (2*π^5)
  have h := integral_sq_le_product hF (momentPower_integrable hf 4 h6) hB
    (fun _ => by positivity) (fun _ => by positivity)
    (fun ξ => mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (criticalConvolution_nonneg f ξ)))
    (fun ξ => by
      have hh := mul_le_mul_of_nonneg_left (norm_Bq_sq_angular hf h4 hd ξ)
        (show 0≤‖ξ‖^4*‖f ξ‖^2 by positivity)
      nlinarith only [hh])
  have hp := h.2
  rw [integral_const_mul] at hp
  have ht := weightedCriticalConvolution_total hf h4 h5
  have hmul := mul_le_mul_of_nonneg_left ht (show 0≤(∫ ξ,‖ξ‖^4*‖f ξ‖^2)* (2*π^5) by positivity)
  have he : (∫ ξ,‖ξ‖^4*‖f ξ‖^2)=Q 2 f := by unfold Q; norm_num
  rw [he] at hp hmul
  nlinarith only [hp,hmul]

#print axioms weightedCriticalDensity_integrable
#print axioms weightedCriticalConvolution_total
#print axioms angular_enstrophy_pairing


/-- Fractional Fourier moments of an actual smooth solution, with integer
powers of |ξ| (the H^{1/2} and H^{3/2} squared norms are powers 1 and 3). -/
theorem hasDerivWithinAt_momentPower {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) (n : ℕ) {t : ℝ} (ht : t∈Icc 0 T) :
    HasDerivWithinAt (fun s => momentPower n (fun ξ => v (ξ,s)))
      (∫ ξ, ‖ξ‖^n*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) (Icc 0 T) t := by
  obtain ⟨Cv,hCv⟩ := h.pesos (n+4)
  obtain ⟨Ci,hCi⟩ := h.pesos (n+2)
  obtain ⟨Cd,hCd⟩ := (Suave.reg0 (h.suave_dv 0)).2 0
  have hb := (integrable_inv_pow (le_refl 4)).const_mul (2*Cv*Cd)
  show HasDerivWithinAt (fun s => ∫ ξ, ‖ξ‖^n*‖v (ξ,s)‖^2) _ _ _
  refine hasDerivWithinAt_integral_gen (V:=ℝ) (F:=fun s ξ => ‖ξ‖^n*‖v (ξ,s)‖^2)
    (F':=fun s ξ => ‖ξ‖^n*(2*inner ℝ (v (ξ,s)) (dv c v (ξ,s))))
    (convex_Icc 0 T) ht (fun s hs => ?_) ?_ hb (fun ξ s hs => ?_) (fun ξ s hs => ?_)
  · exact ((continuous_norm.pow _).mul ((h.cont_slice hs).norm.pow 2)).aestronglyMeasurable
  · exact momentPower_integrable (h.cont_slice ht) n (hCi t ht)
  · exact ((h.deq ξ s hs).norm_sq).const_mul _
  · have hw : 1≤1+‖ξ‖ := by linarith [norm_nonneg ξ]
    have e1 := (hCv s hs).le_inv ξ
    have e2 := (hCd s hs).le ξ
    have hCv0 := (hCv s hs).nonneg
    have hi := abs_real_inner_le_norm (v (ξ,s)) (dv c v (ξ,s))
    have hi' : ‖inner ℝ (v (ξ,s)) (dv c v (ξ,s))‖≤‖v (ξ,s)‖*‖dv c v (ξ,s)‖ := by rw [Real.norm_eq_abs]; exact hi
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h3 : ‖ξ‖^n≤(1+‖ξ‖)^n := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    have h4 : (1+‖ξ‖)^n*((1+‖ξ‖)^(n+4))⁻¹=((1+‖ξ‖)^4)⁻¹ := by rw [pow_add]; field_simp
    calc
      _ ≤ (1+‖ξ‖)^n*(2*(‖v (ξ,s)‖*‖dv c v (ξ,s)‖)) := by gcongr
      _ ≤ (1+‖ξ‖)^n*(2*(Cv*((1+‖ξ‖)^(n+4))⁻¹*Cd)) := by gcongr
      _ = 2*Cv*Cd*((1+‖ξ‖)^n*((1+‖ξ‖)^(n+4))⁻¹) := by ring
      _ = _ := by rw [h4]

theorem integrable_inner_Bil_power {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) (n : ℕ) {t : ℝ} (ht : t∈Icc 0 T) :
    Integrable (fun ξ => ‖ξ‖^n*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re) := by
  obtain ⟨Cv,hCv⟩ := h.pesos (n+4)
  obtain ⟨Cb,hCb⟩ := (Suave.reg0 (h.suave_Bil 0)).2 0
  have hc1 := h.cont_slice ht
  have hc2 : Continuous (fun ξ => Bil v v (ξ,t)) := (Suave.reg0 (h.suave_Bil 0)).1 t ht
  have hm : Continuous (fun ξ => ‖ξ‖^n*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re) :=
    (continuous_norm.pow _).mul (Complex.continuous_re.comp (hc1.inner hc2))
  apply ((integrable_inv_pow (le_refl 4)).const_mul (Cv*Cb)).mono' hm.aestronglyMeasurable
  filter_upwards [] with ξ
  have h1 := (hCv t ht).le_inv ξ
  have hCv0 := (hCv t ht).nonneg
  have h2 := (hCb t ht).le ξ
  have hi : |(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re| ≤ ‖v (ξ,t)‖*‖Bil v v (ξ,t)‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
  have h3 : ‖ξ‖^n≤(1+‖ξ‖)^n := pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg ξ]) _
  have h4 : (1+‖ξ‖)^n*((1+‖ξ‖)^(n+4))⁻¹=((1+‖ξ‖)^4)⁻¹ := by rw [pow_add]; field_simp
  calc
    _ ≤ (1+‖ξ‖)^n*(‖v (ξ,t)‖*‖Bil v v (ξ,t)‖) := by gcongr
    _ ≤ (1+‖ξ‖)^n*(Cv*((1+‖ξ‖)^(n+4))⁻¹*Cb) := by gcongr
    _ = Cv*Cb*((1+‖ξ‖)^n*((1+‖ξ‖)^(n+4))⁻¹) := by ring
    _ = _ := by rw [h4]

theorem momentPower_deriv_eq {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) (n : ℕ) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ ξ, ‖ξ‖^n*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) =
      -(2*c)*momentPower (n+2) (fun ξ => v (ξ,t))+
      2*∫ ξ, ‖ξ‖^n*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re := by
  obtain ⟨C,hC⟩ := h.pesos (n+2+2)
  have hQ := momentPower_integrable (h.cont_slice ht) (n+2) (hC t ht)
  have hB := integrable_inner_Bil_power h n ht
  have he : (fun ξ => ‖ξ‖^n*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) =
    fun ξ => -(2*c)*(‖ξ‖^(n+2)*‖v (ξ,t)‖^2)+2*(‖ξ‖^n*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re) := by
    funext ξ
    rw [inner_dv,pow_add]; ring
  rw [he,integral_add (hQ.const_mul _) (hB.const_mul _),integral_const_mul,integral_const_mul]
  rfl

noncomputable def criticalK : ℝ := sqrt (2*π^5)

theorem criticalK_pos : 0<criticalK := Real.sqrt_pos.2 (by positivity)
theorem criticalK_sq : criticalK^2=2*π^5 := Real.sq_sqrt (by positivity)

theorem critical_pairing_linear {f : E3 → C3} (hf : Continuous f)
    {C₃ C₄ C₅ : ℝ} (h3 : Cota 3 C₃ f) (h4 : Cota 4 C₄ f) (h5 : Cota 5 C₅ f)
    (hd : ∀ ξ, ip ξ (f ξ)=0) :
    (∫ ξ,‖ξ‖*‖f ξ‖*‖Bq f ξ‖) ≤ criticalK*sqrt (momentPower 1 f)*momentPower 3 f := by
  have h1 := critical_nonlinear_pairing hf h4 h5 hd
  have h2 := critical_interpolation hf h3 h5
  have h3' := mul_le_mul_of_nonneg_left h2 (show 0≤2*π^5*momentPower 3 f by exact mul_nonneg (by positivity) (momentPower_nonneg _ _))
  have hsq : (∫ ξ,‖ξ‖*‖f ξ‖*‖Bq f ξ‖)^2 ≤
    (criticalK*sqrt (momentPower 1 f)*momentPower 3 f)^2 := by
    rw [mul_pow,mul_pow,criticalK_sq,Real.sq_sqrt (momentPower_nonneg _ _)]
    nlinarith only [h1,h3']
  have hn : 0≤criticalK*sqrt (momentPower 1 f)*momentPower 3 f := mul_nonneg (mul_nonneg criticalK_pos.le (Real.sqrt_nonneg _)) (momentPower_nonneg _ _)
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) hn hsq

theorem critical_real_derivative_bound {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ ξ,‖ξ‖^1*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) ≤
      -2*(c-criticalK*sqrt (momentPower 1 (fun ξ => v (ξ,t))))*momentPower 3 (fun ξ => v (ξ,t)) := by
  let f := fun ξ => v (ξ,t)
  obtain ⟨C3,h3⟩ := h.pesos 3
  obtain ⟨C4,h4⟩ := h.pesos 4
  obtain ⟨C5,h5⟩ := h.pesos 5
  have hp := critical_pairing_linear (h.cont_slice ht) (h3 t ht) (h4 t ht) (h5 t ht) (fun ξ => h.div (ξ,t))
  have hFi := (integral_sq_le_product
    (show Measurable (fun ξ => ‖ξ‖*‖f ξ‖*‖Bq f ξ‖) from
        ((continuous_norm.mul (h.cont_slice ht).norm).mul (continuous_Bq_slice (h.cont_slice ht) (h4 t ht)).norm).measurable)
    (momentPower_integrable (h.cont_slice ht) 3 (h5 t ht))
    ((criticalConvolution_integrable (h.cont_slice ht) (h4 t ht)).const_mul (2*π^5))
    (fun _ => by positivity) (fun _ => by positivity)
    (fun ξ => mul_nonneg (by positivity) (criticalConvolution_nonneg f ξ))
    (fun ξ => by
      have hh := mul_le_mul_of_nonneg_left (norm_Bq_sq_angular (h.cont_slice ht) (h4 t ht) (fun ξ => h.div (ξ,t)) ξ)
        (show 0≤‖ξ‖^2*‖f ξ‖^2 by positivity)
      nlinarith only [hh])).1
  have hN := integral_mono (integrable_inner_Bil_power h 1 ht) hFi (fun ξ => by
    have hi : (inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re≤‖v (ξ,t)‖*‖Bil v v (ξ,t)‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [Bil_eq_Bq] at hi
    simp only [pow_one,Bil_eq_Bq]
    change ‖ξ‖*(inner ℂ (f ξ) (Bq f ξ)).re ≤ ‖ξ‖*‖f ξ‖*‖Bq f ξ‖
    calc
      _ ≤ ‖ξ‖*(‖f ξ‖*‖Bq f ξ‖) := mul_le_mul_of_nonneg_left hi (norm_nonneg ξ)
      _ = _ := by ring)
  rw [momentPower_deriv_eq h 1 ht]
  change - (2*c)*momentPower 3 f+2*(∫ ξ,‖ξ‖^1*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re) ≤ _
  change (∫ ξ,‖ξ‖^1*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re) ≤ _ at hN
  linarith [hN.trans hp]

#print axioms hasDerivWithinAt_momentPower
#print axioms momentPower_deriv_eq
#print axioms criticalK_sq
#print axioms critical_pairing_linear
#print axioms critical_real_derivative_bound


theorem angular_enstrophy_derivative_bound {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ ξ,‖ξ‖^(2*1)*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) ≤
      -c*Q 2 (fun ξ => v (ξ,t))+
        (4*π^5/c)*Q 1 (fun ξ => v (ξ,t))*momentPower 3 (fun ξ => v (ξ,t)) := by
  let f := fun ξ => v (ξ,t)
  obtain ⟨C4,h4⟩ := h.pesos 4
  obtain ⟨C5,h5⟩ := h.pesos 5
  obtain ⟨C6,h6⟩ := h.pesos 6
  have hp := angular_enstrophy_pairing (h.cont_slice ht) (h4 t ht) (h5 t ht) (h6 t ht) (fun ξ => h.div (ξ,t))
  let J := ∫ ξ,‖ξ‖^2*‖f ξ‖*‖Bq f ξ‖
  have hJ : 0≤J := integral_nonneg fun _ => by positivity
  have hp' : J^2 ≤ Q 2 f*(4*π^5*Q 1 f*momentPower 3 f) := by change J^2≤_ at hp; nlinarith only [hp]
  have hB : 0≤4*π^5*Q 1 f*momentPower 3 f := by
    exact mul_nonneg (mul_nonneg (by positivity) (Q_nonneg _ _)) (momentPower_nonneg _ _)
  have hYoung := le_amgm_of_sq_le hJ (Q_nonneg 2 f) hB h.hc hp'
  have hN := integral_mono (integrable_inner_Bil h 1 ht) (integrable_norm_Bil h 1 ht) (fun ξ => by
    have hi : (inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re≤‖v (ξ,t)‖*‖Bil v v (ξ,t)‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    exact mul_le_mul_of_nonneg_left hi (by positivity))
  rw [deriv_Q_eq h 1 ht]
  have he : (∫ ξ, ‖ξ‖^(2*1)*(‖v (ξ,t)‖*‖Bil v v (ξ,t)‖))=J := by
    unfold J f
    apply integral_congr_ae
    filter_upwards [] with ξ
    rw [Bil_eq_Bq]
    norm_num
    ring
  rw [he] at hN
  change -(2*c)*Q 2 f+2*(∫ ξ,‖ξ‖^(2*1)*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re) ≤ _
  have he' : (4*π^5*Q 1 f*momentPower 3 f)/c=(4*π^5/c)*Q 1 f*momentPower 3 f := by ring
  rw [he'] at hYoung
  linarith

theorem momentPower3_pos_of_one_pos {f : E3 → C3} (hf : Continuous f)
    {C5 : ℝ} (h5 : Cota 5 C5 f) (hX : 0<momentPower 1 f) : 0<momentPower 3 f := by
  by_contra! hz
  have hzero : momentPower 3 f=0 := le_antisymm hz (momentPower_nonneg _ _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun ξ : E3 => show 0≤‖ξ‖^3*‖f ξ‖^2 by positivity))
    (momentPower_integrable hf 3 h5)).mp hzero
  have hae' : (fun ξ : E3 => ‖ξ‖*‖f ξ‖^2) =ᵐ[volume] 0 := by
    filter_upwards [hae] with ξ hξ
    change ‖ξ‖^3*‖f ξ‖^2=0 at hξ
    change ‖ξ‖*‖f ξ‖^2=0
    rcases mul_eq_zero.mp hξ with h | h
    · have h0 : ‖ξ‖=0 := by by_contra hh; exact pow_ne_zero 3 hh h
      rw [h0,zero_mul]
    · rw [h,mul_zero]
  have hx : momentPower 1 f=0 := by
    unfold momentPower; simp only [pow_one]
    rw [integral_congr_ae hae']; simp
  linarith

theorem critical_fourier_barrier {c T M : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) (hM : 0<M) (hsmall : criticalK*sqrt M<c)
    (hX : momentPower 1 (fun ξ => v (ξ,0))≤M) :
    ∀ t∈Icc 0 T, momentPower 1 (fun ξ => v (ξ,t))≤M := by
  let y := fun t => momentPower 1 (fun ξ => v (ξ,t))
  let y' := fun t => ∫ ξ,‖ξ‖^1*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))
  have hc : ContinuousOn y (Icc 0 T) := fun t ht => (hasDerivWithinAt_momentPower h 1 ht).continuousWithinAt
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ici t) t := by
    intro t ht
    have hlocal : Icc (0:ℝ) T ∈ 𝓝[Ici t] t := by
      refine mem_nhdsWithin.mpr ⟨Iio T,isOpen_Iio,ht.2,?_⟩
      intro s hs
      exact ⟨ht.1.trans hs.2,hs.1.le⟩
    exact (hasDerivWithinAt_momentPower h 1 (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hlocal
  have hb : ∀ t∈Ico 0 T, y t=M → y' t<0 := by
    intro t ht he
    have ht' := Ico_subset_Icc_self ht
    have hu := critical_real_derivative_bound h ht'
    change y' t≤-2*(c-criticalK*sqrt (y t))*momentPower 3 (fun ξ => v (ξ,t)) at hu
    rw [he] at hu
    obtain ⟨C5,h5⟩ := h.pesos 5
    have hy := momentPower3_pos_of_one_pos (h.cont_slice ht') (h5 t ht') (show 0<y t by rwa [he])
    exact hu.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hsmall) hy])
  exact fun t ht => image_le_of_deriv_right_lt_deriv_boundary hc hd hX
    (B:=fun _ => M) (B':=fun _ => 0) (fun t => hasDerivAt_const t M)
    (fun t ht he => hb t ht he) ht

noncomputable def criticalMargin (c M : ℝ) : ℝ := c-criticalK*sqrt M
noncomputable def criticalExponent (c M : ℝ) : ℝ := (4*π^5/c)/(2*criticalMargin c M)

/-- Exponential Lyapunov combination: E exp(aX) is decreasing. The
cross term cancels the same Y in the critical and enstrophy inequalities;
no additional time integral or Gronwall hypothesis is introduced. -/
theorem critical_fourier_enstrophy {c T M : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) (hM : 0<M) (hsmall : criticalK*sqrt M<c)
    (hX : momentPower 1 (fun ξ => v (ξ,0))≤M) :
    ∀ t∈Icc 0 T, Q 1 (fun ξ => v (ξ,t))≤
      Q 1 (fun ξ => v (ξ,0))*exp (criticalExponent c M*momentPower 1 (fun ξ => v (ξ,0))) := by
  let X := fun t => momentPower 1 (fun ξ => v (ξ,t))
  let Y := fun t => momentPower 3 (fun ξ => v (ξ,t))
  let E := fun t => Q 1 (fun ξ => v (ξ,t))
  let Z := fun t => Q 2 (fun ξ => v (ξ,t))
  let X' := fun t => ∫ ξ,‖ξ‖^1*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))
  let E' := fun t => ∫ ξ,‖ξ‖^(2*1)*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))
  let δ := criticalMargin c M
  let a := criticalExponent c M
  have hδ : 0<δ := sub_pos.mpr hsmall
  have ha : 0<a := by dsimp [a,criticalExponent]; positivity [h.hc,hδ]
  have hae : a*(2*δ)=4*π^5/c := by
    dsimp [a,criticalExponent]; change (4*π^5/c/(2*δ))*(2*δ)=_
    field_simp [hδ.ne']
  have hbar := critical_fourier_barrier h hM hsmall hX
  let L := fun t => E t*exp (a*X t)
  let L' := fun t => (E' t+a*E t*X' t)*exp (a*X t)
  have hd : ∀ t∈Icc 0 T, HasDerivWithinAt L (L' t) (Icc 0 T) t := by
    intro t ht
    have hx := (hasDerivWithinAt_momentPower h 1 ht).const_mul a
    have hh := (hasDerivWithinAt_Q h 1 ht).mul hx.exp
    apply hh.congr_deriv
    unfold L' E' E X' X
    ring
  have hn : ∀ t∈Icc 0 T, L' t≤0 := by
    intro t ht
    have hY : 0≤Y t := momentPower_nonneg _ _
    have hE : 0≤E t := Q_nonneg _ _
    have hZ : 0≤Z t := Q_nonneg _ _
    have hsqrt := Real.sqrt_le_sqrt (hbar t ht)
    have hK := mul_le_mul_of_nonneg_left hsqrt criticalK_pos.le
    have hdx := critical_real_derivative_bound h ht
    change X' t≤-2*(c-criticalK*sqrt (X t))*Y t at hdx
    have hx' : X' t≤-2*δ*Y t := by
      have hh := mul_le_mul_of_nonneg_right hK hY
      dsimp [δ,criticalMargin]
      linarith
    have hde := angular_enstrophy_derivative_bound h ht
    change E' t≤-c*Z t+(4*π^5/c)*E t*Y t at hde
    have hprod := mul_le_mul_of_nonneg_left hx' (show 0≤a*E t by positivity)
    have hcancel : a*E t*(-2*δ*Y t) = -(4*π^5/c)*E t*Y t := by
      calc _ = -(a*(2*δ))*E t*Y t := by ring
           _ = _ := by rw [hae]
    rw [hcancel] at hprod
    have hsum : E' t+a*E t*X' t≤0 := by
      have hcz : 0≤c*Z t := mul_nonneg h.hc.le hZ
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hsum (Real.exp_pos _).le
  have hanti := antitoneOn_of_deriv hd hn
  intro t ht
  have hL := hanti ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1
  have hEt : 0≤E t := Q_nonneg _ _
  have hXt : 0≤X t := momentPower_nonneg _ _
  have hExp : 1≤exp (a*X t) := Real.one_le_exp_iff.mpr (mul_nonneg ha.le hXt)
  have hle : E t≤L t := by
    unfold L
    simpa using mul_le_mul_of_nonneg_left hExp hEt
  exact hle.trans hL

#print axioms angular_enstrophy_derivative_bound
#print axioms momentPower3_pos_of_one_pos
#print axioms critical_fourier_barrier
#print axioms critical_fourier_enstrophy


/-- Exact critical datum class, a strict intrinsic numerical inequality. -/
def AngularCriticalSmallData (ν : ℝ) (S : SchwartzMap E3 E3) : Prop :=
  momentPower 1 (v0S S)<8*ν^2/π

theorem critical_margin_exists (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hs : AngularCriticalSmallData ν S) :
    ∃ M : ℝ, 0<M ∧ momentPower 1 (v0S S)≤M ∧ criticalK*sqrt M<4*π^2*ν := by
  let X := momentPower 1 (v0S S)
  let cap := 8*ν^2/π
  let M := (X+cap)/2
  have hX : 0≤X := momentPower_nonneg _ _
  have hcap : 0<cap := by dsimp [cap]; positivity
  have hlt : X<cap := hs
  have hM : 0<M := by dsimp [M]; positivity
  have hMle : X≤M := by dsimp [M]; linarith
  have hMlt : M<cap := by dsimp [M]; linarith
  refine ⟨M,hM,hMle,?_⟩
  apply (sq_lt_sq₀ (show 0≤criticalK*sqrt M by exact mul_nonneg criticalK_pos.le (Real.sqrt_nonneg _))
    (by positivity : 0≤4*π^2*ν)).mp
  rw [mul_pow,criticalK_sq,Real.sq_sqrt hM.le]
  have hmul := mul_lt_mul_of_pos_left hMlt (show 0<2*π^5 by positivity)
  have he : (2*π^5)*cap=(4*π^2*ν)^2 := by
    unfold cap
    field_simp [Real.pi_ne_zero]
    ring
  rwa [he] at hmul

theorem O3_angular_critical_small (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, ATK.LigacaoNS.div S x=0) (small : AngularCriticalSmallData ν S)
    {T : ℝ} (hT : modeloNS.SmoothOn (ν,(S : E3 → E3)) T) :
    ∃ B, ∀ t∈Ico 0 T, modeloNS.enstrophy (ν,(S : E3 → E3)) t≤B := by
  obtain ⟨M,hM,hX,hsmall⟩ := critical_margin_exists ν hν S small
  obtain ⟨U,P,hU⟩ := hT
  let c := 4*π^2*ν
  refine ⟨4*π^2*(Q 1 (v0S S)*exp (criticalExponent c M*momentPower 1 (v0S S))),fun t ht => ?_⟩
  obtain ⟨T',ht',v,hv,hd,hh⟩ := ATK.NSClassicalConsumers.fourier_ext_before hν S hdiv hU ht
  have hpos := ht.1.trans_lt ht'
  have hF := solF_of_sol hν hpos hv hd hh
  have hlocal := solucaoLocal_de_sol hν hpos hv hd hh
  obtain ⟨R,hR⟩ := hv.cota
  have hinit : (fun ξ => v (ξ,0)) = (v0S S : E3 → C3) := funext fun ξ => sol_zero hpos.le hv ξ
  have hB : ∀ x, ∀ s∈Icc 0 t, ‖Ufis v (x,s)‖≤R*Kp 4 :=
    fun x s _ => norm_Ufis_le hv hF hR x s
  rw [ATK.NSTerminalLocalDischarge.model_enstrophy_eq hν hlocal ⟨ht.1,ht'⟩ hB,
    enstrofia_eq_Q hF ⟨ht.1,ht'.le⟩]
  have hb := critical_fourier_enstrophy hF hM hsmall (by rwa [hinit]) t ⟨ht.1,ht'.le⟩
  rw [hinit] at hb
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem global_angular_critical_small (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, ATK.LigacaoNS.div S x=0) (small : AngularCriticalSmallData ν S) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  by_contra hn
  obtain ⟨T,hT,hs,hblow⟩ := (EnstrophyBlowupCriterion_iff_classical modeloNS).mp ATK.NSCriterio.criterio (ν,(S : E3 → E3))
    ⟨hν,⟨S,rfl⟩,hdiv⟩ hn
  obtain ⟨B,hB⟩ := O3_angular_critical_small ν hν S hdiv small hs
  obtain ⟨t,ht,hlt⟩ := hblow B
  exact (not_lt_of_ge (hB t ht)) hlt

theorem gaussianSwirl_global_critical :
    modeloNS.GlobalSmooth ((43/20:ℝ),(gaussianSwirl (27/10):E3 → E3)) := by
  apply global_angular_critical_small (43/20) (by norm_num) (gaussianSwirl (27/10)) (gaussianSwirl_div_free _)
  unfold AngularCriticalSmallData momentPower
  simp only [pow_one]
  exact gaussianSwirl_angular_threshold

/-- The new class supplies the actual window required by the original
producer, rather than merely a global flag or a weakened endpoint. -/
theorem angular_critical_produces_window (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, ATK.LigacaoNS.div S x=0) (small : AngularCriticalSmallData ν S) :
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ s t : ℝ, 0≤s ∧ s≤t ∧ t<T ∧
        (Q 0 (fun ξ => v (ξ,s)))^2 <
          (Q 0 (fun ξ => v (ξ,t)))^2+4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s) := by
  obtain ⟨Tref,hreach,⟨Ur,Pr,hUr⟩⟩ := reach_of_local_bounds ν hν S hdiv
    (fun T _ hT => O3_angular_critical_small ν hν S hdiv small hT)
  let c := 4*π^2*ν
  have hc : 0<c := by positivity
  let τ := safeTime c (Q 0 (v0S S))
  have hτ : 0≤τ := safeTime_nonneg hc
  obtain ⟨T,hτT,v,hv,hd,hh⟩ :=
    ATK.NSClassicalConsumers.fourier_ext_before hν S hdiv hUr ⟨hτ,hreach⟩
  let t := (τ+T)/2
  have ht : t<T := by dsimp [t]; linarith
  have hτt : τ<t := by dsimp [t]; linarith
  refine ⟨T,hτ.trans_lt hτT,v,hv,hd,hh,0,t,le_rfl,hτ.trans hτt.le,ht,?_⟩
  have hinit : (fun ξ => v (ξ,0))=(v0S S:E3 → C3) :=
    funext fun ξ => sol_zero (hτ.trans hτT.le) hv ξ
  rw [hinit,sub_zero]
  change Q 0 (v0S S)^2 < (Q 0 (fun ξ => v (ξ,t)))^2+4*c*(κ c)^2*t
  have he : 4*c*(κ c)^2*τ = Q 0 (v0S S)^2 := by
    dsimp [τ,safeTime]
    field_simp [hc.ne',(κ_pos hc).ne']
  have hlt := mul_lt_mul_of_pos_left hτt (show 0<4*c*(κ c)^2 by positivity [κ_pos hc])
  linarith [sq_nonneg (Q 0 (fun ξ => v (ξ,t)))]

/-- Remove the certified critical class in-place from the residual
energy-window producer. The original exact consumer remains unchanged. -/
def HighDataBeyondAngularCritical : Prop :=
  ∀ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3), (∀ x, ATK.LigacaoNS.div S x=0) →
    (S : E3 → E3) ≠ (fun _ => 0) →
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S →
    T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ < safeTime (4*π^2*ν) (Q 0 (v0S S)) →
    ¬ PicardIntegratedCertificate ν hν S →
    ¬ AngularCriticalSmallData ν S →
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ s t : ℝ, 0≤s ∧ s≤t ∧ t<T ∧
        (Q 0 (fun ξ => v (ξ,s)))^2 <
          (Q 0 (fun ξ => v (ξ,t)))^2+4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s)

theorem no_integrated_iff_beyond_angular : HighDataNoIntegratedFloor ↔ HighDataBeyondAngularCritical := by
  constructor
  · intro h ν hν S hdiv hz hs ht hi _
    exact h ν hν S hdiv hz hs ht hi
  · intro h ν hν S hdiv hz hs ht hi
    by_cases hc : AngularCriticalSmallData ν S
    · exact angular_critical_produces_window ν hν S hdiv hc
    · exact h ν hν S hdiv hz hs ht hi hc

theorem O3_iff_beyond_angular_critical :
    EnstrophyAPrioriBoundQ modeloNS ↔ HighDataBeyondAngularCritical :=
  O3_iff_no_integrated_floor.trans no_integrated_iff_beyond_angular

/-- Strict extension of the existing cover, by an actual smooth nonzero
datum which defeats all previous tests but is certified globally smooth. -/
theorem angular_critical_strict_extension :
    ∃ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3),
      (∀ x, ATK.LigacaoNS.div S x=0) ∧ (S:E3 → E3) ≠ (fun _ => 0) ∧
      ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S ∧
      T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ < safeTime (4*π^2*ν) (Q 0 (v0S S)) ∧
      ¬ PicardIntegratedCertificate ν hν S ∧ AngularCriticalSmallData ν S ∧
      modeloNS.GlobalSmooth (ν,(S:E3 → E3)) := by
  have hν : 0<(43/20:ℝ) := by norm_num
  have h := gaussianSwirl_excludes_current_cover hν
  refine ⟨43/20,hν,gaussianSwirl (27/10),gaussianSwirl_div_free _,gaussianSwirl_nonzero (by norm_num),
    h.1,h.2.1,h.2.2,?_,gaussianSwirl_global_critical⟩
  unfold AngularCriticalSmallData momentPower
  simp only [pow_one]
  exact gaussianSwirl_angular_threshold

#print axioms angular_critical_produces_window
#print axioms no_integrated_iff_beyond_angular
#print axioms O3_iff_beyond_angular_critical
#print axioms angular_critical_strict_extension
#print axioms critical_margin_exists
#print axioms O3_angular_critical_small
#print axioms global_angular_critical_small
#print axioms gaussianSwirl_global_critical


#print axioms radial_primitive_zero
#print axioms radialFrac_tendsto_zero
#print axioms radialFrac2_tendsto_zero
#print axioms radialPrimitive_tendsto
#print axioms radialRational3D_one_integrable
#print axioms radialRational3D_scale
#print axioms basis_e2_norm
#print axioms basis_e2_transverse_sq
#print axioms rationalCoordWeight_integrable
#print axioms rationalCoordWeight_sum
#print axioms basis_transverse_radial_integral
#print axioms transverse_radial_integrable
#print axioms feynmanAngular_measurable
#print axioms feynmanAngular_nonneg
#print axioms feynmanAngular_shift
#print axioms feynmanAngular_slice_integrable
#print axioms angularRiesz_ae_feynman
#print axioms criticalEnergyDensity_nonneg
#print axioms criticalEnergyDensity_integrable
#print axioms criticalConvolution_nonneg
#print axioms momentPower_nonneg
#print axioms momentPower_even
#print axioms criticalDensity_total
#print axioms criticalConvolution_eq_convolution
#print axioms criticalConvolution_integrable
#print axioms le_amgm_of_sq_le
#print axioms continuous_Bq_slice
#print axioms weightedCriticalDensity_total
#print axioms criticalDensity_bound
#print axioms weightedCriticalConvolution_bound
#print axioms weightedCriticalConvolution_integrable
#print axioms integrable_inner_Bil_power
#print axioms criticalK_pos
#print axioms angularTransverse
#print axioms angularConvolution
#print axioms radialRational1
#print axioms radialPrimitive
#print axioms radialRational3D
#print axioms rationalCoordWeight
#print axioms angularBeta
#print axioms angularRiesz
#print axioms feynmanAngular
#print axioms angularKernel
#print axioms criticalEnergyDensity
#print axioms criticalConvolution
#print axioms momentPower
#print axioms weightedCriticalDensity
#print axioms criticalK
#print axioms criticalMargin
#print axioms criticalExponent
#print axioms AngularCriticalSmallData
#print axioms HighDataBeyondAngularCritical




/-- Exact interpolation between genuine kinetic energy and enstrophy. -/
theorem angular_energy_interpolation {f : E3 → C3} (hf : Continuous f) {C : ℝ}
    (h4 : Cota 4 C f) :
    (momentPower 1 f)^2 ≤ Q 0 f * Q 1 f := by
  have h0 := integrable_Q (m:=4) (k:=0) (by decide) hf h4
  have h1 := integrable_Q (m:=4) (k:=1) (by decide) hf h4
  have hm : Measurable (fun ξ : E3 => ‖ξ‖ * ‖f ξ‖^2) := by fun_prop
  have h := integral_sq_le_product hm h0 h1
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    (fun ξ => by ring_nf; exact le_rfl)
  simpa [momentPower,Q] using h.2

theorem critical_fourier_barrier_after {c T M : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {s : ℝ} (hs : s∈Icc 0 T) (hM : 0<M) (hsmall : criticalK*sqrt M<c)
    (hX : momentPower 1 (fun ξ => v (ξ,s))≤M) :
    ∀ t∈Icc s T, momentPower 1 (fun ξ => v (ξ,t))≤M := by
  let y := fun t => momentPower 1 (fun ξ => v (ξ,t))
  let y' := fun t => ∫ ξ,‖ξ‖^1*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))
  have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  have hc : ContinuousOn y (Icc s T) := fun t ht => (hasDerivWithinAt_momentPower h 1 (hsub ht)).continuousWithinAt.mono hsub
  have hd : ∀ t ∈ Ico s T, HasDerivWithinAt y (y' t) (Ici t) t := by
    intro t ht
    have hlocal : Icc (0:ℝ) T ∈ 𝓝[Ici t] t := by
      refine mem_nhdsWithin.mpr ⟨Iio T,isOpen_Iio,ht.2,?_⟩
      intro s hs
      exact ⟨(hsub (Ico_subset_Icc_self ht)).1.trans hs.2,hs.1.le⟩
    exact (hasDerivWithinAt_momentPower h 1 (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin hlocal
  have hb : ∀ t∈Ico s T, y t=M → y' t<0 := by
    intro t ht he
    have ht' := hsub (Ico_subset_Icc_self ht)
    have hu := critical_real_derivative_bound h ht'
    change y' t≤-2*(c-criticalK*sqrt (y t))*momentPower 3 (fun ξ => v (ξ,t)) at hu
    rw [he] at hu
    obtain ⟨C5,h5⟩ := h.pesos 5
    have hy := momentPower3_pos_of_one_pos (h.cont_slice ht') (h5 t ht') (show 0<y t by rwa [he])
    exact hu.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hsmall) hy])
  exact fun t ht => image_le_of_deriv_right_lt_deriv_boundary hc hd hX
    (B:=fun _ => M) (B':=fun _ => 0) (fun t => hasDerivAt_const t M)
    (fun t ht he => hb t ht he) ht


theorem critical_fourier_enstrophy_after {c T M : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {s : ℝ} (hs : s∈Icc 0 T) (hM : 0<M) (hsmall : criticalK*sqrt M<c)
    (hX : momentPower 1 (fun ξ => v (ξ,s))≤M) :
    ∀ t∈Icc s T, Q 1 (fun ξ => v (ξ,t))≤
      Q 1 (fun ξ => v (ξ,s))*exp (criticalExponent c M*momentPower 1 (fun ξ => v (ξ,s))) := by
  let X := fun t => momentPower 1 (fun ξ => v (ξ,t))
  let Y := fun t => momentPower 3 (fun ξ => v (ξ,t))
  let E := fun t => Q 1 (fun ξ => v (ξ,t))
  let Z := fun t => Q 2 (fun ξ => v (ξ,t))
  let X' := fun t => ∫ ξ,‖ξ‖^1*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))
  let E' := fun t => ∫ ξ,‖ξ‖^(2*1)*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))
  let δ := criticalMargin c M
  let a := criticalExponent c M
  have hδ : 0<δ := sub_pos.mpr hsmall
  have ha : 0<a := by dsimp [a,criticalExponent]; positivity [h.hc,hδ]
  have hae : a*(2*δ)=4*π^5/c := by
    dsimp [a,criticalExponent]; change (4*π^5/c/(2*δ))*(2*δ)=_
    field_simp [hδ.ne']
  have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  have hbar := critical_fourier_barrier_after h hs hM hsmall hX
  let L := fun t => E t*exp (a*X t)
  let L' := fun t => (E' t+a*E t*X' t)*exp (a*X t)
  have hd : ∀ t∈Icc s T, HasDerivWithinAt L (L' t) (Icc s T) t := by
    intro t ht
    have hx := (hasDerivWithinAt_momentPower h 1 (hsub ht)).const_mul a
    have hh := (hasDerivWithinAt_Q h 1 (hsub ht)).mul hx.exp
    apply (hh.mono hsub).congr_deriv
    unfold L' E' E X' X
    ring
  have hn : ∀ t∈Icc s T, L' t≤0 := by
    intro t ht
    have hY : 0≤Y t := momentPower_nonneg _ _
    have hE : 0≤E t := Q_nonneg _ _
    have hZ : 0≤Z t := Q_nonneg _ _
    have hsqrt := Real.sqrt_le_sqrt (hbar t ht)
    have hK := mul_le_mul_of_nonneg_left hsqrt criticalK_pos.le
    have hdx := critical_real_derivative_bound h (hsub ht)
    change X' t≤-2*(c-criticalK*sqrt (X t))*Y t at hdx
    have hx' : X' t≤-2*δ*Y t := by
      have hh := mul_le_mul_of_nonneg_right hK hY
      dsimp [δ,criticalMargin]
      linarith
    have hde := angular_enstrophy_derivative_bound h (hsub ht)
    change E' t≤-c*Z t+(4*π^5/c)*E t*Y t at hde
    have hprod := mul_le_mul_of_nonneg_left hx' (show 0≤a*E t by positivity)
    have hcancel : a*E t*(-2*δ*Y t) = -(4*π^5/c)*E t*Y t := by
      calc _ = -(a*(2*δ))*E t*Y t := by ring
           _ = _ := by rw [hae]
    rw [hcancel] at hprod
    have hsum : E' t+a*E t*X' t≤0 := by
      have hcz : 0≤c*Z t := mul_nonneg h.hc.le hZ
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hsum (Real.exp_pos _).le
  have hanti : AntitoneOn L (Icc s T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s T) (f' := L')
      (fun q hq => (hd q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hd q (interior_subset hq)).mono interior_subset
    · intro q hq
      exact hn q (interior_subset hq)
  intro t ht
  have hL := hanti ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1
  have hEt : 0≤E t := Q_nonneg _ _
  have hXt : 0≤X t := momentPower_nonneg _ _
  have hExp : 1≤exp (a*X t) := Real.one_le_exp_iff.mpr (mul_nonneg ha.le hXt)
  have hle : E t≤L t := by
    unfold L
    simpa using mul_le_mul_of_nonneg_left hExp hEt
  exact hle.trans hL


#print axioms angular_energy_interpolation
#print axioms critical_fourier_barrier_after
#print axioms critical_fourier_enstrophy_after
/-- Critical mass threshold on the genuine Fourier model. -/
noncomputable def angularCap (c : ℝ) : ℝ := c^2/criticalK^2

theorem angularCap_pos {c : ℝ} (hc : 0<c) : 0<angularCap c := by
  unfold angularCap
  positivity [criticalK_pos]

theorem angularCap_physical (ν : ℝ) : angularCap (4*π^2*ν)=8*ν^2/π := by
  rw [angularCap,criticalK_sq]
  field_simp [Real.pi_ne_zero] <;> ring

theorem angular_margin_for_slice {c X : ℝ} (hc : 0<c) (hX : 0≤X) (hsmall : X<angularCap c) :
    ∃ M : ℝ, 0<M ∧ X≤M ∧ criticalK*sqrt M<c := by
  let M := (X+angularCap c)/2
  have hcap := angularCap_pos hc
  have hM : 0<M := by dsimp [M]; positivity
  have hMle : X≤M := by dsimp [M]; linarith
  have hMlt : M<angularCap c := by dsimp [M]; linarith
  refine ⟨M,hM,hMle,?_⟩
  apply (sq_lt_sq₀ (mul_nonneg criticalK_pos.le (Real.sqrt_nonneg _)) hc.le).mp
  rw [mul_pow,Real.sq_sqrt hM.le]
  have hm := mul_lt_mul_of_pos_left hMlt (sq_pos_of_pos criticalK_pos)
  have he : criticalK^2*angularCap c=c^2 := by unfold angularCap; field_simp [criticalK_pos.ne']
  rwa [he] at hm

theorem O3_of_angular_slice (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, ATK.LigacaoNS.div S x = 0) {T' : ℝ} (hT' : 0 < T')
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T' v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p) = 0)
    (hh : ∀ ξ t, v (-ξ,t) = cj (v (ξ,t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T')
    (hentry : momentPower 1 (fun ξ => v (ξ,t₀)) < angularCap (4*π^2*ν)) :
    ∃ B, ∀ T, modeloNS.SmoothOn (ν,(S : E3 → E3)) T →
      ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B := by
  let c := 4*π^2*ν
  have hc : 0 < c := by positivity
  have hF := solF_of_sol hν hT' hv hd hh
  have hL := solucaoLocal_de_sol hν hT' hv hd hh
  obtain ⟨M,hM,hXM,hsmall⟩ := angular_margin_for_slice hc (momentPower_nonneg _ _) hentry
  let B := Q 1 (fun ξ => v (ξ,t₀))*exp (criticalExponent c M*momentPower 1 (fun ξ => v (ξ,t₀)))
  obtain ⟨C,hC⟩ := cota_energia hF.reg0
  obtain ⟨R,hR⟩ := hv.cota
  refine ⟨max C (4*π^2*B),fun T hT t ht => ?_⟩
  by_cases hle : t ≤ t₀
  · have ht' : t ∈ Ico 0 T' := ⟨ht.1,hle.trans_lt ht₀.2⟩
    have hBW : ∀ x, ∀ s ∈ Icc 0 t, ‖Ufis v (x,s)‖ ≤ R*Kp 4 :=
      fun x s _ => norm_Ufis_le hv hF hR x s
    rw [ATK.NSTerminalLocalDischarge.model_enstrophy_eq hν hL ht' hBW,
      (enstrofia_Ufis hF (Ico_subset_Icc_self ht')).2]
    exact (hC t (Ico_subset_Icc_self ht')).2.trans (le_max_left _ _)
  · have hlt : t₀ < t := lt_of_not_ge hle
    obtain ⟨U,P,hU⟩ := hT
    obtain ⟨Tw,hTw,w,hw,hwd,hwh⟩ :=
      ATK.NSClassicalConsumers.fourier_ext_before hν S hdiv hU ht
    have hTwpos := ht.1.trans_lt hTw
    have hwF := solF_of_sol hν hTwpos hw hwd hwh
    have hwL := solucaoLocal_de_sol hν hTwpos hw hwd hwh
    have hEq := sol_unique hv hw ht₀.1 ht₀.2.le (hlt.trans hTw).le
    have hf : (fun ξ => w (ξ,t₀)) = fun ξ => v (ξ,t₀) :=
      funext fun ξ => (hEq ξ t₀ ⟨ht₀.1,le_rfl⟩).symm
    have hb := critical_fourier_enstrophy_after hwF ⟨ht₀.1,(hlt.trans hTw).le⟩ hM hsmall
      (by rwa [hf]) t ⟨hlt.le,hTw.le⟩
    rw [hf] at hb
    change Q 1 (fun ξ => w (ξ,t))≤B at hb
    obtain ⟨Rw,hRw⟩ := hw.cota
    have hBW : ∀ x, ∀ s ∈ Icc 0 t, ‖Ufis w (x,s)‖ ≤ Rw*Kp 4 :=
      fun x s _ => norm_Ufis_le hw hwF hRw x s
    rw [ATK.NSTerminalLocalDischarge.model_enstrophy_eq hν hwL ⟨ht.1,hTw⟩ hBW,
      enstrofia_eq_Q hwF ⟨ht.1,hTw.le⟩]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_max_right _ _)


theorem entry_of_angular_window {c T : ℝ} {v : E3 × ℝ → C3} (h : SolF c T v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hbudget : (Q 0 (fun ξ => v (ξ,s)))^2 <
      (Q 0 (fun ξ => v (ξ,t)))^2 + 4*c*(angularCap c)^2*(t-s)) :
    ∃ q ∈ Icc s t, momentPower 1 (fun ξ => v (ξ,q)) < angularCap c := by
  let a := fun q => Q 0 (fun ξ => v (ξ,q))
  let b := fun q => Q 1 (fun ξ => v (ξ,q))
  let f := fun q => a q ^ 2 + 4*c*(angularCap c)^2*q
  let f' := fun q => -(4*c)*(a q*b q) + 4*c*(angularCap c)^2
  change a s^2 < a t^2 + 4*c*(angularCap c)^2*(t-s) at hbudget
  change ∃ q ∈ Icc s t, momentPower 1 (fun ξ => v (ξ,q)) < angularCap c
  by_contra! hn
  have hsub : Icc s t ⊆ Icc 0 T := fun q hq => ⟨hs.trans hq.1,hq.2.trans ht⟩
  have hderiv : ∀ q ∈ Icc s t, HasDerivWithinAt f (f' q) (Icc s t) q := by
    intro q hq
    have h1 := (energy_derivative_exact h (hsub hq)).pow 2
    have h2 : HasDerivWithinAt (fun x : ℝ => 4*c*(angularCap c)^2*x)
        (4*c*(angularCap c)^2) (Icc 0 T) q := by
      simpa using ((hasDerivAt_id q).const_mul (4*c*(angularCap c)^2)).hasDerivWithinAt
    have h3 := (h1.add h2).mono hsub
    convert h3 using 1
    simp only [f',a,b]
    ring
  have hn' : ∀ q ∈ Icc s t, f' q ≤ 0 := by
    intro q hq
    obtain ⟨C,hC⟩ := h.pesos 4
    have hI := angular_energy_interpolation (h.cont_slice (hsub hq)) (hC q (hsub hq))
    have hsq := pow_le_pow_left₀ (angularCap_pos h.hc).le (hn q hq) 2
    have hprod : (angularCap c)^2 ≤ a q*b q := hsq.trans hI
    have hm := mul_le_mul_of_nonneg_left hprod (by positivity [h.hc] : 0 ≤ 4*c)
    dsimp [f']
    linarith
  have anti : AntitoneOn f (Icc s t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (f' := f') (fun q hq => (hderiv q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hderiv q (interior_subset hq)).mono interior_subset
    · intro q hq
      exact hn' q (interior_subset hq)
  have hle := anti ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst
  dsimp [f] at hle
  linarith


theorem O3_of_angular_window (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, ATK.LigacaoNS.div S x = 0) {T : ℝ} (hT : 0 < T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p) = 0)
    (hh : ∀ ξ t, v (-ξ,t) = cj (v (ξ,t)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T)
    (hbudget : (Q 0 (fun ξ => v (ξ,s)))^2 <
      (Q 0 (fun ξ => v (ξ,t)))^2 +
        4*(4*π^2*ν)*(angularCap (4*π^2*ν))^2*(t-s)) :
    ∃ B, ∀ T', modeloNS.SmoothOn (ν,(S : E3 → E3)) T' →
      ∀ t ∈ Ico 0 T', modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B := by
  obtain ⟨q,hq,hentry⟩ := entry_of_angular_window (solF_of_sol hν hT hv hd hh)
    hs hst ht.le hbudget
  exact O3_of_angular_slice ν hν S hdiv hT hv hd hh
    (show q ∈ Ico 0 T from ⟨hs.trans hq.1,hq.2.trans_lt ht⟩) hentry

/-- Global smoothness follows from the attained energy-window certificate,
with no requirement to reach the previously chosen safe time. -/
theorem global_of_angular_window (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, ATK.LigacaoNS.div S x = 0) {T : ℝ} (hT : 0 < T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p) = 0)
    (hh : ∀ ξ t, v (-ξ,t) = cj (v (ξ,t)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T)
    (hbudget : (Q 0 (fun ξ => v (ξ,s)))^2 <
      (Q 0 (fun ξ => v (ξ,t)))^2 +
        4*(4*π^2*ν)*(angularCap (4*π^2*ν))^2*(t-s)) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  obtain ⟨B,hB⟩ := O3_of_angular_window ν hν S hdiv hT hv hd hh hs hst ht hbudget
  by_contra hn
  obtain ⟨T',_,hS,hblow⟩ := (EnstrophyBlowupCriterion_iff_classical modeloNS).mp ATK.NSCriterio.criterio
    (ν,(S : E3 → E3)) ⟨hν,⟨S,rfl⟩,hdiv⟩ hn
  obtain ⟨q',hq',hlt⟩ := hblow B
  exact (not_lt_of_ge (hB T' hS q' hq')) hlt


#print axioms angularCap
#print axioms angularCap_pos
#print axioms angularCap_physical
#print axioms angular_margin_for_slice
#print axioms O3_of_angular_slice
#print axioms entry_of_angular_window
#print axioms O3_of_angular_window
#print axioms global_of_angular_window

/-- The new critical cap is strictly larger, with a rational comparison
that does not approximate either the viscosity or the actual integral I₁. -/
theorem kappa_lt_three_fifths_angularCap {c : ℝ} (hc : 0<c) :
    κ c < (3/5:ℝ)*angularCap c := by
  let D := (337/12:ℝ)*π^2*(I₁+1)
  have hD : 0<D := by dsimp [D]; positivity [I₁_nonneg]
  have hK : 0<criticalK^2 := sq_pos_of_pos criticalK_pos
  have hπ2 : π^2≤10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have hπ3 : π^3≤(63/2:ℝ) := by
    calc
      π^3 = π^2*π := by ring
      _ ≤ 10*π := mul_le_mul_of_nonneg_right hπ2 Real.pi_pos.le
      _ ≤ _ := by linarith [Real.pi_lt_d2]
  have hI : 4≤I₁+1 := by linarith [Ione_ge_pi,Real.pi_gt_three]
  have hd : 2*π^3<(3/5:ℝ)*(337/12)*(I₁+1) := by linarith
  have hcomp : criticalK^2 < (3/5:ℝ)*D := by
    rw [criticalK_sq]
    have hm := mul_lt_mul_of_pos_right hd (show 0<π^2 by positivity)
    dsimp [D]
    linarith only [hm]
  change c^2/D < (3/5:ℝ)*(c^2/criticalK^2)
  rw [← mul_div_assoc]
  apply (div_lt_div_iff₀ hD hK).2
  have hm := mul_lt_mul_of_pos_left hcomp (sq_pos_of_pos hc)
  nlinarith only [hm]

theorem kappa_lt_angularCap {c : ℝ} (hc : 0<c) : κ c < angularCap c :=
  (kappa_lt_three_fifths_angularCap hc).trans
    (by linarith [angularCap_pos hc])

noncomputable def angularSafeTime (c A : ℝ) : ℝ := A^2/(4*c*(angularCap c)^2)

theorem angularSafeTime_nonneg {c A : ℝ} (hc : 0<c) : 0≤angularSafeTime c A := by
  unfold angularSafeTime
  positivity [angularCap_pos hc]

theorem angularSafeTime_lt_old {c A : ℝ} (hc : 0<c) (hA : A ≠ 0) :
    angularSafeTime c A < (9/25:ℝ)*safeTime c A := by
  have hk := κ_pos hc
  have hcap := angularCap_pos hc
  have hh := pow_lt_pow_left₀ (kappa_lt_three_fifths_angularCap hc) hk.le (by decide : (2:ℕ)≠0)
  have hpos : 0<4*c*(angularCap c)^2 := by positivity
  have hpos' : 0<4*c*(κ c)^2 := by positivity
  unfold angularSafeTime safeTime
  rw [← mul_div_assoc]
  apply (div_lt_div_iff₀ hpos hpos').2
  have hm := mul_lt_mul_of_pos_left hh (show 0<A^2*(4*c) by positivity)
  nlinarith only [hm]

/-- If the actual classical solution survives beyond the shorter time,
the critical entry is forced. No survival is assumed or inferred
without the supplied classical local solution. -/
theorem global_of_angular_reaching (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, ATK.LigacaoNS.div S x=0) {Tref : ℝ}
    (hreach : angularSafeTime (4*π^2*ν) (Q 0 (v0S S)) < Tref)
    (href : modeloNS.SmoothOn (ν,(S : E3 → E3)) Tref) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  let c := 4*π^2*ν
  have hc : 0<c := by positivity
  let τ := angularSafeTime c (Q 0 (v0S S))
  have hτ : 0≤τ := angularSafeTime_nonneg hc
  obtain ⟨U,P,hU⟩ := href
  obtain ⟨T,hτT,v,hv,hd,hh⟩ :=
    ATK.NSClassicalConsumers.fourier_ext_before hν S hdiv hU ⟨hτ,hreach⟩
  let t := (τ+T)/2
  have ht : t<T := by dsimp [t]; linarith
  have hτt : τ<t := by dsimp [t]; linarith
  apply global_of_angular_window ν hν S hdiv (hτ.trans_lt hτT) hv hd hh
    (s:=0) (t:=t) le_rfl (hτ.trans hτt.le) ht
  have hinit : (fun ξ => v (ξ,0))=(v0S S:E3 → C3) :=
    funext fun ξ => sol_zero (hτ.trans hτT.le) hv ξ
  rw [hinit,sub_zero]
  change Q 0 (v0S S)^2 < (Q 0 (fun ξ => v (ξ,t)))^2+4*c*(angularCap c)^2*t
  have he : 4*c*(angularCap c)^2*τ = Q 0 (v0S S)^2 := by
    dsimp [τ,angularSafeTime]
    field_simp [hc.ne',(angularCap_pos hc).ne']
  have hlt := mul_lt_mul_of_pos_left hτt (show 0<4*c*(angularCap c)^2 by positivity [angularCap_pos hc])
  linarith [sq_nonneg (Q 0 (fun ξ => v (ξ,t)))]

#print axioms kappa_lt_three_fifths_angularCap
#print axioms kappa_lt_angularCap
#print axioms angularSafeTime
#print axioms angularSafeTime_nonneg
#print axioms angularSafeTime_lt_old
#print axioms global_of_angular_reaching


theorem angular_entry_produces_original_window (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, ATK.LigacaoNS.div S x=0)
    (hbound : ∃ B, ∀ T, modeloNS.SmoothOn (ν,(S : E3 → E3)) T →
      ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B) :
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ s t : ℝ, 0≤s ∧ s≤t ∧ t<T ∧
        (Q 0 (fun ξ => v (ξ,s)))^2 <
          (Q 0 (fun ξ => v (ξ,t)))^2+4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s) := by
  obtain ⟨B,hB⟩ := hbound
  obtain ⟨Tref,hreach,⟨Ur,Pr,hUr⟩⟩ := reach_of_local_bounds ν hν S hdiv
    (fun T _ hT => ⟨B,hB T hT⟩)
  let c := 4*π^2*ν
  have hc : 0<c := by positivity
  let τ := safeTime c (Q 0 (v0S S))
  have hτ : 0≤τ := safeTime_nonneg hc
  obtain ⟨T,hτT,v,hv,hd,hh⟩ :=
    ATK.NSClassicalConsumers.fourier_ext_before hν S hdiv hUr ⟨hτ,hreach⟩
  let t := (τ+T)/2
  have ht : t<T := by dsimp [t]; linarith
  have hτt : τ<t := by dsimp [t]; linarith
  refine ⟨T,hτ.trans_lt hτT,v,hv,hd,hh,0,t,le_rfl,hτ.trans hτt.le,ht,?_⟩
  have hinit : (fun ξ => v (ξ,0))=(v0S S:E3 → C3) :=
    funext fun ξ => sol_zero (hτ.trans hτT.le) hv ξ
  rw [hinit,sub_zero]
  change Q 0 (v0S S)^2 < (Q 0 (fun ξ => v (ξ,t)))^2+4*c*(κ c)^2*t
  have he : 4*c*(κ c)^2*τ = Q 0 (v0S S)^2 := by
    dsimp [τ,safeTime]
    field_simp [hc.ne',(κ_pos hc).ne']
  have hlt := mul_lt_mul_of_pos_left hτt (show 0<4*c*(κ c)^2 by positivity [κ_pos hc])
  linarith [sq_nonneg (Q 0 (fun ξ => v (ξ,t)))]


/-- The actual critical mass must enter the subcritical region, not
necessarily pass a prechosen kinetic-energy product or time threshold. -/
def HighDataAttainsAngularEntry : Prop :=
  ∀ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3), (∀ x, ATK.LigacaoNS.div S x=0) →
    (S : E3 → E3) ≠ (fun _ => 0) →
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S →
    T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ < safeTime (4*π^2*ν) (Q 0 (v0S S)) →
    ¬ PicardIntegratedCertificate ν hν S →
    ¬ AngularCriticalSmallData ν S →
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        momentPower 1 (fun ξ => v (ξ,t)) < angularCap (4*π^2*ν)


theorem beyond_angular_iff_attained_entry :
    HighDataBeyondAngularCritical ↔ HighDataAttainsAngularEntry := by
  constructor
  · intro h ν hν S hdiv hz hs ht hi ha
    obtain ⟨T,hT,v,hv,hd,hh,s,t,hs',hst,ht',hb⟩ :=
      h ν hν S hdiv hz hs ht hi ha
    let c := 4*π^2*ν
    have hc : 0<c := by positivity
    have hκ := kappa_lt_angularCap hc
    have hsq := pow_le_pow_left₀ (κ_pos hc).le hκ.le 2
    have hfac := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (show 0≤4*c by positivity))
      (sub_nonneg.mpr hst)
    obtain ⟨q,hq,hentry⟩ := entry_of_angular_window
      (solF_of_sol hν hT hv hd hh) hs' hst ht'.le
      (hb.trans_le (add_le_add_right hfac _))
    exact ⟨T,hT,v,hv,hd,hh,q,⟨hs'.trans hq.1,hq.2.trans_lt ht'⟩,hentry⟩
  · intro h ν hν S hdiv hz hs ht hi ha
    obtain ⟨T,hT,v,hv,hd,hh,t,ht',hentry⟩ :=
      h ν hν S hdiv hz hs ht hi ha
    exact angular_entry_produces_original_window ν hν S hdiv
      (O3_of_angular_slice ν hν S hdiv hT hv hd hh ht' hentry)

theorem O3_iff_attained_angular_entry :
    EnstrophyAPrioriBoundQ modeloNS ↔ HighDataAttainsAngularEntry :=
  O3_iff_beyond_angular_critical.trans beyond_angular_iff_attained_entry

/-- Necessary bound throughout every genuine local interval of any
hypothetical finite-time failure. -/
theorem failure_angular_window_budget (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, ATK.LigacaoNS.div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    (hfail : ¬ modeloNS.GlobalSmooth (ν,(S : E3 → E3)))
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t<T) :
    (Q 0 (fun ξ => v (ξ,t)))^2 +
        4*(4*π^2*ν)*(angularCap (4*π^2*ν))^2*(t-s) ≤
      (Q 0 (fun ξ => v (ξ,s)))^2 := by
  by_contra! hbudget
  exact hfail (global_of_angular_window ν hν S hdiv hT hv hd hh hs hst ht hbudget)

#print axioms angular_entry_produces_original_window
#print axioms HighDataAttainsAngularEntry
#print axioms beyond_angular_iff_attained_entry
#print axioms O3_iff_attained_angular_entry
#print axioms failure_angular_window_budget


/-- In physical viscosity the exact angular safe horizon simplifies:
all factors of π cancel, and no asymptotic approximation is involved. -/
theorem angularSafeTime_physical (ν A : ℝ) (hν : 0<ν) :
    angularSafeTime (4*π^2*ν) A = A^2/(1024*ν^5) := by
  rw [angularSafeTime,angularCap_physical]
  field_simp [Real.pi_ne_zero,hν.ne'] <;> ring

theorem failure_horizon_le_angularSafeTime (ν : ℝ) (hν : 0<ν)
    (S : SchwartzMap E3 E3) (hdiv : ∀ x, ATK.LigacaoNS.div S x=0)
    (hfail : ¬ modeloNS.GlobalSmooth (ν,(S:E3 → E3))) {T : ℝ}
    (hT : modeloNS.SmoothOn (ν,(S:E3 → E3)) T) :
    T ≤ (Q 0 (v0S S))^2/(1024*ν^5) := by
  rw [←angularSafeTime_physical ν _ hν]
  by_contra! h
  exact hfail (global_of_angular_reaching ν hν S hdiv h hT)

#print axioms angularSafeTime_physical
#print axioms failure_horizon_le_angularSafeTime


/-- The radial variance is strictly positive for every genuine nonzero continuous
Fourier slice of positive critical energy. A nonzero continuous density cannot
be supported on a single frequency sphere. -/
theorem critical_interpolation_strict {f : E3 → C3} (hf : Continuous f)
    {C1 C2 C3' : ℝ} (h1 : Cota 3 C1 f) (h2 : Cota 4 C2 f) (h3 : Cota 5 C3' f)
    (hX : 0 < momentPower 1 f) :
    (Q 1 f)^2 < momentPower 1 f * momentPower 3 f := by
  let X := momentPower 1 f
  let E := Q 1 f
  let Y := momentPower 3 f
  let a := E / X
  let g := fun ξ : E3 => ‖ξ‖ * (‖ξ‖ - a)^2 * ‖f ξ‖^2
  have hgc : Continuous g := by unfold g; fun_prop
  have hgn : ∀ ξ, 0 ≤ g ξ := fun ξ => by unfold g; positivity
  have hI1 := momentPower_integrable hf 1 h1
  have hI2 := integrable_Q (k:=1) (m:=4) (by decide) hf h2
  have hI3 := momentPower_integrable hf 3 h3
  have hge : g = fun ξ : E3 => (‖ξ‖^3*‖f ξ‖^2 - (2*a)*(‖ξ‖^(2*1)*‖f ξ‖^2)) + a^2*(‖ξ‖^1*‖f ξ‖^2) := by
    funext ξ
    unfold g
    ring
  have hIg : Integrable g := by
    rw [hge]
    exact (hI3.sub (hI2.const_mul (2*a))).add (hI1.const_mul (a^2))
  have hval : (∫ ξ, g ξ) = Y - 2*a*E + a^2*X := by
    have hi := integral_add (hI3.sub (hI2.const_mul (2*a))) (hI1.const_mul (a^2))
    change (∫ ξ : E3, (‖ξ‖^3*‖f ξ‖^2 - (2*a)*(‖ξ‖^(2*1)*‖f ξ‖^2)) + a^2*(‖ξ‖^1*‖f ξ‖^2)) =
      (∫ ξ : E3, ‖ξ‖^3*‖f ξ‖^2 - (2*a)*(‖ξ‖^(2*1)*‖f ξ‖^2)) +
      (∫ ξ : E3, a^2*(‖ξ‖^1*‖f ξ‖^2)) at hi
    rw [integral_sub hI3 (hI2.const_mul (2*a)),integral_const_mul,integral_const_mul] at hi
    rw [hge]
    exact hi
  by_contra! hn
  change X*Y ≤ E^2 at hn
  have hX' : 0<X := hX
  have hval' : X*(∫ ξ,g ξ)=X*Y-E^2 := by
    rw [hval]
    dsimp [a]
    field_simp [hX'.ne'] <;> ring
  have hzero : (∫ ξ,g ξ)=0 := by
    have hi : 0 ≤ ∫ ξ,g ξ := integral_nonneg (show 0≤g from hgn)
    apply le_antisymm _ hi
    by_contra! hp
    nlinarith only [hval',hn,mul_pos hX' hp]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hgn) hIg).mp hzero
  have heq : g = fun _ => 0 := (Continuous.ae_eq_iff_eq volume hgc continuous_const).mp hae
  have hex : ∃ x : E3, ‖x‖ * ‖f x‖^2 ≠ 0 := by
    by_contra! h
    have hz : X=0 := by
      unfold X momentPower
      simp only [pow_one,h,integral_zero]
    linarith
  obtain ⟨x,hx⟩ := hex
  have hnx : 0<‖x‖ := by
    by_contra! h
    exact hx (by rw [le_antisymm h (norm_nonneg _),zero_mul])
  have hfx : f x ≠ 0 := by
    intro h
    exact hx (by simp [h])
  have hr (y : E3) (hy : 0<‖y‖) (hfy : f y ≠ 0) : ‖y‖=a := by
    have hz : g y=0 := congrFun heq y
    unfold g at hz
    have hf' := norm_pos_iff.mpr hfy
    by_contra hne
    exact (ne_of_gt (mul_pos (mul_pos hy (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (sq_pos_of_pos hf'))) hz
  have hxa := hr x hnx hfx
  have hopen : IsOpen {y : E3 | f y ≠ 0} := isOpen_ne.preimage hf
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen x hfx
  let k := 1+δ/(2*‖x‖)
  let y := k • x
  have hk : 0<k := by dsimp [k]; positivity
  have hdist : dist y x = δ/2 := by
    rw [dist_eq_norm]
    change ‖k • x - x‖ = _
    have he : k • x - x = (k-1) • x := by rw [sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by dsimp [k]; linarith [div_nonneg hδ.le (show 0≤2*‖x‖ by positivity)])]
    dsimp [k]
    field_simp [hnx.ne'] <;> ring
  have hyf : f y ≠ 0 := hball (Metric.mem_ball.mpr (by rw [hdist]; linarith))
  have hyn : ‖y‖=‖x‖+δ/2 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    dsimp [k]
    field_simp [hnx.ne'] <;> ring
  have hya := hr y (by rw [hyn]; positivity) hyf
  linarith


/-- At equality of the global critical cap the genuine nonlinear pairing is
strictly smaller than viscous dissipation; no spectral support can be a sphere. -/
theorem critical_derivative_strict_at_cap {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t ∈ Icc 0 T)
    (heq : momentPower 1 (fun ξ => v (ξ,t)) = angularCap c) :
    (∫ ξ, ‖ξ‖^1*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) < 0 := by
  let f := fun ξ => v (ξ,t)
  let Y := momentPower 3 f
  let J := ∫ ξ, ‖ξ‖*‖f ξ‖*‖Bq f ξ‖
  obtain ⟨C3,h3⟩ := h.pesos 3
  obtain ⟨C4,h4⟩ := h.pesos 4
  obtain ⟨C5,h5⟩ := h.pesos 5
  have hf := h.cont_slice ht
  have hX : 0 < momentPower 1 f := by change 0 < momentPower 1 (fun ξ => v (ξ,t)); rw [heq]; exact angularCap_pos h.hc
  have hY : 0<Y := momentPower3_pos_of_one_pos hf (h5 t ht) hX
  have hvar := critical_interpolation_strict hf (h3 t ht) (h4 t ht) (h5 t ht) hX
  have hJ := critical_nonlinear_pairing hf (h4 t ht) (h5 t ht) (fun ξ => h.div (ξ,t))
  have hJ0 : 0≤J := integral_nonneg fun _ => by positivity
  have hs : J^2 < (c*Y)^2 := by
    change J^2≤2*π^5*Y*(Q 1 f)^2 at hJ
    have hmul := mul_lt_mul_of_pos_left hvar (show 0<2*π^5*Y by positivity)
    change 2*π^5*Y*(Q 1 f)^2 < 2*π^5*Y*(momentPower 1 f*Y) at hmul
    have heq' : momentPower 1 f=angularCap c := heq
    rw [heq'] at hmul
    have hcap : 2*π^5*angularCap c = c^2 := by
      rw [angularCap,criticalK_sq]
      field_simp [Real.pi_ne_zero]
    have he : 2*π^5*Y*(angularCap c*Y)=(c*Y)^2 := by
      calc _ = (2*π^5*angularCap c)*Y^2 := by ring
           _ = _ := by rw [hcap]; ring
    rw [he] at hmul
    exact hJ.trans_lt hmul
  have hJlt := (sq_lt_sq₀ hJ0 (mul_nonneg h.hc.le hY.le)).mp hs
  have hFi := (integral_sq_le_product
    (show Measurable (fun ξ => ‖ξ‖*‖f ξ‖*‖Bq f ξ‖) from
        ((continuous_norm.mul hf.norm).mul (continuous_Bq_slice hf (h4 t ht)).norm).measurable)
    (momentPower_integrable hf 3 (h5 t ht))
    ((criticalConvolution_integrable hf (h4 t ht)).const_mul (2*π^5))
    (fun _ => by positivity) (fun _ => by positivity)
    (fun ξ => mul_nonneg (by positivity) (criticalConvolution_nonneg f ξ))
    (fun ξ => by
      have hh := mul_le_mul_of_nonneg_left (norm_Bq_sq_angular hf (h4 t ht) (fun ξ => h.div (ξ,t)) ξ)
        (show 0≤‖ξ‖^2*‖f ξ‖^2 by positivity)
      nlinarith only [hh])).1
  have hN := integral_mono (integrable_inner_Bil_power h 1 ht) hFi (fun ξ => by
    have hi : (inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re≤‖v (ξ,t)‖*‖Bil v v (ξ,t)‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [Bil_eq_Bq] at hi
    simp only [pow_one,Bil_eq_Bq]
    change ‖ξ‖*(inner ℂ (f ξ) (Bq f ξ)).re ≤ ‖ξ‖*‖f ξ‖*‖Bq f ξ‖
    calc
      _ ≤ ‖ξ‖*(‖f ξ‖*‖Bq f ξ‖) := mul_le_mul_of_nonneg_left hi (norm_nonneg ξ)
      _ = _ := by ring)
  rw [momentPower_deriv_eq h 1 ht]
  change -(2*c)*Y+2*(∫ ξ,‖ξ‖^1*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re) < _
  change (∫ ξ,‖ξ‖^1*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re) ≤ J at hN
  linarith only [hN,hJlt]

/-- A negative right derivative gives an actually attained smaller value
strictly before the current local time horizon. -/
theorem attained_lt_of_right_derivative {F : ℝ → ℝ} {d t T : ℝ}
    (h : HasDerivWithinAt F d (Icc 0 T) t) (ht : t ∈ Ico 0 T) (hd : d < 0) :
    ∃ q ∈ Ioo t T, F q < F t := by
  have hlocal : Icc (0:ℝ) T ∈ 𝓝[Ioi t] t := by
    refine mem_nhdsWithin.mpr ⟨Iio T,isOpen_Iio,ht.2,?_⟩
    intro q hq
    exact ⟨ht.1.trans hq.2.le,hq.1.le⟩
  have hd' := h.mono_of_mem_nhdsWithin hlocal
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hd'
  have he : Ioi t \ {t}=Ioi t := by
    ext x
    simp only [Set.mem_sdiff,mem_Ioi,mem_singleton_iff]
    exact ⟨fun h => h.1,fun h => ⟨h,ne_of_gt h⟩⟩
  rw [he] at hlim
  have hlt := hlim.eventually_lt_const hd
  have hT : ∀ᶠ q in 𝓝[Ioi t] t, q < T :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ q in 𝓝 t, q<T from isOpen_Iio.mem_nhds ht.2)
  have ht' : ∀ᶠ q in 𝓝[Ioi t] t, t < q := self_mem_nhdsWithin
  letI : (𝓝[Ioi t] t).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨q,hq,hqt,hqT⟩ := (hlt.and (ht'.and hT)).exists
  rw [slope_def_field] at hq
  have hp := (div_lt_iff₀ (sub_pos.mpr hqt)).mp hq
  exact ⟨q,⟨hqt,hqT⟩,by linarith⟩

theorem angular_closed_slice_attains_entry {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t ∈ Ico 0 T)
    (hcap : momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap c) :
    ∃ q ∈ Ico 0 T, momentPower 1 (fun ξ => v (ξ,q)) < angularCap c := by
  rcases hcap.lt_or_eq with hlt | heq
  · exact ⟨t,ht,hlt⟩
  · have hder := hasDerivWithinAt_momentPower h 1 (Ico_subset_Icc_self ht)
    have hneg := critical_derivative_strict_at_cap h (Ico_subset_Icc_self ht) heq
    obtain ⟨q,hq,hlt⟩ := attained_lt_of_right_derivative hder ht hneg
    exact ⟨q,⟨ht.1.trans hq.1.le,hq.2⟩,hlt.trans_le hcap⟩


/-- All genuine initial data at or below the exact critical cap produce
a strict entry on the original Fourier solution. -/
theorem initial_closed_angular_entry (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0)
    (hcap : momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν)) :
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        momentPower 1 (fun ξ => v (ξ,t)) < angularCap (4*π^2*ν) := by
  let D := dadoNS ν hν S
  let T := T₀ D.c D.M₀
  have hD : DadoSim D := ⟨ip_v0 S hdiv,herm_v0 S⟩
  have hT := T₀_pos D.hc D.M₀
  obtain ⟨v,hv,hd,hh⟩ := ext_local hD
  have hF := solF_of_sol hν hT hv hd hh
  have hinit : (fun ξ => v (ξ,0))=(v0S S:E3 → C3) :=
    funext fun ξ => sol_zero hT.le hv ξ
  obtain ⟨q,hq,hlt⟩ := angular_closed_slice_attains_entry hF
    (show (0:ℝ)∈Ico 0 T from ⟨le_rfl,hT⟩) (by rwa [hinit])
  exact ⟨T,hT,v,hv,hd,hh,q,hq,hlt⟩

theorem global_angular_critical_closed (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) (hcap : momentPower 1 (v0S S) ≤ 8*ν^2/π) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  obtain ⟨T,hT,v,hv,hd,hh,t,ht,he⟩ := initial_closed_angular_entry ν hν S hdiv
    (by rwa [angularCap_physical])
  obtain ⟨B,hB⟩ := O3_of_angular_slice ν hν S hdiv hT hv hd hh ht he
  by_contra hn
  obtain ⟨T',_,hS,hblow⟩ := (EnstrophyBlowupCriterion_iff_classical modeloNS).mp ATK.NSCriterio.criterio
    (ν,(S : E3 → E3)) ⟨hν,⟨S,rfl⟩,hdiv⟩ hn
  obtain ⟨q,hq,hlt⟩ := hblow B
  exact (not_lt_of_ge (hB T' hS q hq)) hlt

/-- The residual producer has a strictly smaller initial universe and
can return a closed rather than strict critical slice. -/
def HighDataAboveAngularCap : Prop :=
  ∀ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3), (∀ x, div S x=0) →
    (S : E3 → E3) ≠ (fun _ => 0) →
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S →
    T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ < safeTime (4*π^2*ν) (Q 0 (v0S S)) →
    ¬ PicardIntegratedCertificate ν hν S →
    angularCap (4*π^2*ν) < momentPower 1 (v0S S) →
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap (4*π^2*ν)

theorem attained_angular_entry_iff_above_cap :
    HighDataAttainsAngularEntry ↔ HighDataAboveAngularCap := by
  constructor
  · intro h ν hν S hdiv hz hs ht hi hcap
    have hnot : ¬ AngularCriticalSmallData ν S := by
      unfold AngularCriticalSmallData
      rw [←angularCap_physical]
      exact not_lt_of_ge hcap.le
    obtain ⟨T,hT,v,hv,hd,hh,t,ht',he⟩ := h ν hν S hdiv hz hs ht hi hnot
    exact ⟨T,hT,v,hv,hd,hh,t,ht',he.le⟩
  · intro h ν hν S hdiv hz hs ht hi _
    by_cases hcap : momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν)
    · exact initial_closed_angular_entry ν hν S hdiv hcap
    · obtain ⟨T,hT,v,hv,hd,hh,t,ht',he⟩ :=
        h ν hν S hdiv hz hs ht hi (lt_of_not_ge hcap)
      obtain ⟨q,hq,hqcap⟩ := angular_closed_slice_attains_entry
        (solF_of_sol hν hT hv hd hh) ht' he
      exact ⟨T,hT,v,hv,hd,hh,q,hq,hqcap⟩

theorem O3_iff_above_angular_cap :
    EnstrophyAPrioriBoundQ modeloNS ↔ HighDataAboveAngularCap :=
  O3_iff_attained_angular_entry.trans attained_angular_entry_iff_above_cap

/-- A hypothetical non-global datum has strictly supercritical moment
on every genuine attained slice, including the equality boundary. -/
theorem failure_strictly_above_angular_cap (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    (hfail : ¬ modeloNS.GlobalSmooth (ν,(S : E3 → E3))) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    angularCap (4*π^2*ν) < momentPower 1 (fun ξ => v (ξ,t)) := by
  by_contra! hc
  obtain ⟨q,hq,he⟩ := angular_closed_slice_attains_entry (solF_of_sol hν hT hv hd hh) ht hc
  obtain ⟨B,hB⟩ := O3_of_angular_slice ν hν S hdiv hT hv hd hh hq he
  obtain ⟨T',_,hS,hblow⟩ := (EnstrophyBlowupCriterion_iff_classical modeloNS).mp ATK.NSCriterio.criterio
    (ν,(S : E3 → E3)) ⟨hν,⟨S,rfl⟩,hdiv⟩ hfail
  obtain ⟨q',hq',hlt⟩ := hblow B
  exact (not_lt_of_ge (hB T' hS q' hq')) hlt

#print axioms critical_interpolation_strict
#print axioms critical_derivative_strict_at_cap
#print axioms attained_lt_of_right_derivative
#print axioms angular_closed_slice_attains_entry
#print axioms initial_closed_angular_entry
#print axioms global_angular_critical_closed
#print axioms HighDataAboveAngularCap
#print axioms attained_angular_entry_iff_above_cap
#print axioms O3_iff_above_angular_cap
#print axioms failure_strictly_above_angular_cap

/-- A positive-length window of a hypothetical failure spends strictly
more than the exact critical dissipation budget. -/
theorem failure_angular_window_budget_strict (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    (hfail : ¬ modeloNS.GlobalSmooth (ν,(S : E3 → E3)))
    {s t : ℝ} (hs : 0≤s) (hst : s<t) (ht : t<T) :
    (Q 0 (fun ξ => v (ξ,t)))^2 +
        4*(4*π^2*ν)*(angularCap (4*π^2*ν))^2*(t-s) <
      (Q 0 (fun ξ => v (ξ,s)))^2 := by
  let c := 4*π^2*ν
  have hc : 0<c := by positivity
  have h := solF_of_sol hν hT hv hd hh
  let a := fun q => Q 0 (fun ξ => v (ξ,q))
  let b := fun q => Q 1 (fun ξ => v (ξ,q))
  let f := fun q => a q^2 + 4*c*(angularCap c)^2*q
  let f' := fun q => -(4*c)*(a q*b q)+4*c*(angularCap c)^2
  have hsub : Icc s t ⊆ Icc 0 T := fun q hq => ⟨hs.trans hq.1,hq.2.trans ht.le⟩
  have hderiv : ∀ q ∈ Icc s t, HasDerivWithinAt f (f' q) (Icc s t) q := by
    intro q hq
    have h1 := (energy_derivative_exact h (hsub hq)).pow 2
    have h2 : HasDerivWithinAt (fun x : ℝ => 4*c*(angularCap c)^2*x)
        (4*c*(angularCap c)^2) (Icc 0 T) q := by
      simpa using ((hasDerivAt_id q).const_mul (4*c*(angularCap c)^2)).hasDerivWithinAt
    have h3 := (h1.add h2).mono hsub
    convert h3 using 1
    simp only [f',a,b]
    ring
  have hn : ∀ q ∈ Icc s t, f' q < 0 := by
    intro q hq
    have hcap := failure_strictly_above_angular_cap ν hν S hdiv hT hv hd hh hfail
      (show q∈Ico 0 T from ⟨hs.trans hq.1,hq.2.trans_lt ht⟩)
    obtain ⟨C,hC⟩ := h.pesos 4
    have hI := angular_energy_interpolation (h.cont_slice (hsub hq)) (hC q (hsub hq))
    have hsq := pow_lt_pow_left₀ hcap (angularCap_pos hc).le (by decide : (2:ℕ)≠0)
    have hprod : (angularCap c)^2 < a q*b q := hsq.trans_le hI
    have hm := mul_lt_mul_of_pos_left hprod (show 0<4*c by positivity)
    dsimp [f']
    linarith
  have ha : StrictAntiOn f (Icc s t) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc s t)
      (f' := f') (fun q hq => (hderiv q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hderiv q (interior_subset hq)).mono interior_subset
    · intro q hq
      exact hn q (interior_subset hq)
  have hlt := ha ⟨le_rfl,hst.le⟩ ⟨hst.le,le_rfl⟩ hst
  dsimp [f] at hlt
  change a t^2+4*c*(angularCap c)^2*(t-s)<a s^2
  linarith

theorem global_of_angular_window_closed (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    {s t : ℝ} (hs : 0≤s) (hst : s<t) (ht : t<T)
    (hbudget : (Q 0 (fun ξ => v (ξ,s)))^2 ≤
      (Q 0 (fun ξ => v (ξ,t)))^2+4*(4*π^2*ν)*(angularCap (4*π^2*ν))^2*(t-s)) :
    modeloNS.GlobalSmooth (ν,(S:E3 → E3)) := by
  by_contra hn
  exact (not_lt_of_ge hbudget) (failure_angular_window_budget_strict ν hν S hdiv hT hv hd hh hn hs hst ht)

/-- Exact endpoint of the angular safe time, not merely an interval
strictly beyond it, is sufficient when a genuine slice is available. -/
theorem global_of_exact_safe_slice (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    (hA : 0<Q 0 (v0S S))
    (ht : angularSafeTime (4*π^2*ν) (Q 0 (v0S S)) < T) :
    modeloNS.GlobalSmooth (ν,(S:E3 → E3)) := by
  let c := 4*π^2*ν
  let τ := angularSafeTime c (Q 0 (v0S S))
  have hc : 0<c := by positivity
  have hτ : 0<τ := by unfold τ angularSafeTime; positivity [angularCap_pos hc]
  apply global_of_angular_window_closed ν hν S hdiv hT hv hd hh
    (s:=0) (t:=τ) le_rfl hτ ht
  have hinit : (fun ξ => v (ξ,0))=(v0S S:E3 → C3) :=
    funext fun ξ => sol_zero hT.le hv ξ
  rw [hinit,sub_zero]
  change Q 0 (v0S S)^2 ≤ (Q 0 (fun ξ => v (ξ,τ)))^2 + 4*c*(angularCap c)^2*τ
  have he : 4*c*(angularCap c)^2*τ = Q 0 (v0S S)^2 := by
    dsimp [τ,angularSafeTime]
    field_simp [hc.ne',(angularCap_pos hc).ne']
  rw [he]
  linarith [sq_nonneg (Q 0 (fun ξ => v (ξ,τ)))]

#print axioms failure_angular_window_budget_strict
#print axioms global_of_angular_window_closed
#print axioms global_of_exact_safe_slice

/-- A nonzero genuine Gaussian datum lies exactly on the newly included
critical boundary at viscosity one. It is not a limiting zero or a
formal equality imposed on an arbitrary density. -/
theorem gaussianSwirl_exact_angular_boundary :
    let ε := sqrt (6/π)
    let S := gaussianSwirl ε
    (S:E3 → E3) ≠ (fun _ => 0) ∧
      (∀ x, div S x=0) ∧
      momentPower 1 (v0S S)=8/π ∧
      ¬ AngularCriticalSmallData 1 S ∧
      modeloNS.GlobalSmooth (1,(S:E3 → E3)) := by
  dsimp only
  let ε := sqrt (6/π)
  have hε : 0<ε := by unfold ε; positivity
  have he : momentPower 1 (v0S (gaussianSwirl ε)) = 8/π := by
    unfold momentPower
    simp only [pow_one]
    rw [gaussianSwirl_critical_exact]
    change 4/3*(sqrt (6/π))^2=8/π
    rw [Real.sq_sqrt (by positivity)]
    ring
  refine ⟨gaussianSwirl_nonzero hε.ne',gaussianSwirl_div_free _,he,?_,?_⟩
  · unfold AngularCriticalSmallData
    rw [he]
    norm_num
  · apply global_angular_critical_closed 1 (by norm_num) _ (gaussianSwirl_div_free _)
    rw [he]
    norm_num

#print axioms gaussianSwirl_exact_angular_boundary
end ATK.NSSpectralEnergyWindow
