import ATK.NSEnergySafeEntry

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

end ATK.NSSpectralEnergyWindow
