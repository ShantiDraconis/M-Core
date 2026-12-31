import ATK.NSAngularPicardStability20261230
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Real Filter Topology Set
open scoped BoundedContinuousFunction SchwartzMap
open ATK.LigacaoNS (E3 div modeloNS)
open ATK.NSFourierBase ATK.NSPicard ATK.NSEquacao
open ATK.Conditional.NavierStokes
namespace ATK.NSSpectralEnergyWindow
theorem gaussian_supercritical_all_viscosities (ν : ℝ) (hν : 0<ν) :
    ∃ η : ℝ, 0<η ∧ ∀ a ∈ Ioo (1:ℝ) (1+η),
      let S := gaussianSwirl (a*(ν*sqrt (6/π)))
      angularCap (4*π^2*ν) < momentPower 1 (v0S S) ∧
        modeloNS.GlobalSmooth (ν,(S:E3→E3)) := by
  let ε := ν*sqrt (6/π)
  let S₀ := gaussianSwirl ε
  let D := dadoNS ν hν S₀
  let R := Rad (2*D.M₀+1)
  let T := T₀ D.c (2*D.M₀+1)
  have hM0 := D.cota.nonneg
  have hc : 0<D.c := D.hc
  have hT : 0<T := T₀_pos hc _
  have hδ : 128*π*Kp 4*R*sqrt (T/D.c) ≤ 1/2 := cond_T₀ hc _
  have hRbase : 2*(2*D.M₀+1) ≤ R := two_le_Rad _
  have hRD : 2*D.M₀≤R := by linarith
  have hRpos : 0<R := Rad_pos _
  obtain ⟨F,hFR,hfix⟩ := ponto_fixo D hT.le hRD hδ
  have hsol : Sol D T (unw F) := ⟨continuous_unw F,⟨‖F‖,cota_unw F⟩,unw_eq_duh D hT.le hfix⟩
  have hdiv := ip_sol_eq_zero hsol (ip_v0 S₀ (gaussianSwirl_div_free ε))
  have hSF : ATK.NSPicard.S F=F :=
    ponto_fixo_unico D hT.le hδ ((norm_S_le F).trans hFR) hFR
      (by rw [Φ_S D hT.le (herm_v0 S₀),hfix]) hfix
  have hherm : ∀ ξ t, unw F (-ξ,t)=cj (unw F (ξ,t)) := by
    intro ξ t
    have h := unw_S F (-ξ) t
    rw [hSF,neg_neg] at h
    exact h
  have hsolF := solF_of_sol hν hT hsol hdiv hherm
  have hcap : momentPower 1 (v0S S₀)=angularCap (4*π^2*ν) := by
    unfold momentPower
    simp only [pow_one]
    rw [gaussianSwirl_critical_exact,angularCap_physical]
    change 4/3*(ν*sqrt (6/π))^2 = 8*ν^2/π
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hin : (fun ξ => unw F (ξ,0))=(v0S S₀:E3→C3) := funext fun ξ => sol_zero hT.le hsol ξ
  obtain ⟨t₀,ht₀,hentry⟩ := angular_closed_slice_attains_entry hsolF
    (show (0:ℝ)∈Ico 0 T from ⟨le_rfl,hT⟩) (by rw [hin,hcap])
  let X₀ := momentPower 1 (fun ξ => unw F (ξ,t₀))
  let K := 4*R*D.M₀*Kp 7
  have hK : 0≤K := by dsimp [K]; positivity [Kp_nonneg 7,hM0,hRpos]
  let η := min 1 ((angularCap (4*π^2*ν)-X₀)/(2*(K+1)))
  have hη : 0<η := lt_min zero_lt_one (div_pos (sub_pos.mpr hentry) (by positivity))
  refine ⟨η,hη,?_⟩
  intro a ha
  dsimp only
  let E := scaleDado D a
  let S₁ := gaussianSwirl (a*ε)
  have ha0 : 0<a := zero_lt_one.trans ha.1
  have hηle : η≤1 := min_le_left _ _
  have ha2 : a≤2 := by linarith [ha.2]
  have hRE : 2*E.M₀≤R := by
    change 2*(|a| *D.M₀)≤R
    rw [abs_of_pos ha0]
    nlinarith only [hRbase,mul_le_mul_of_nonneg_right ha2 hM0]
  have hEv : E.v₀=v0S S₁ := funext fun ξ => (gaussian_v0_scale a ε ξ).symm
  have hmargin : X₀+4*R*(|1-a| *D.M₀)*Kp 7 < angularCap (4*π^2*ν) := by
    rw [abs_of_nonpos (by linarith [ha.1])]
    have h₁ : (a-1)*K≤η*K := mul_le_mul_of_nonneg_right (by linarith [ha.2]) hK
    have h₂ : η*(2*(K+1)) ≤ angularCap (4*π^2*ν)-X₀ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h₃ : η*K < η*(2*(K+1)) := mul_lt_mul_of_pos_left (by linarith) hη
    have h₄ := lt_of_le_of_lt h₁ (h₃.trans_le h₂)
    dsimp [K] at h₄
    nlinarith only [h₄]
  have hO3 := O3_of_near_certified_picard_data ν hν S₁ (gaussianSwirl_div_free (a*ε)) D E rfl
    (show E.c=4*π^2*ν from rfl) hEv hT hRE hδ (scaleDado_diff D a) F hFR hfix ht₀ hmargin
  refine ⟨?_,global_of_O3_datum ν hν S₁ (gaussianSwirl_div_free (a*ε)) hO3⟩
  change angularCap (4*π^2*ν)<momentPower 1 (v0S S₁)
  unfold momentPower
  simp only [pow_one]
  rw [gaussianSwirl_critical_exact,angularCap_physical]
  have he : ε^2=ν^2*(6/π) := by dsimp only [ε]; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hε : 0<ε := by dsimp [ε]; positivity
  have hsq : 1<a^2 := by nlinarith [ha.1]
  calc
    _ = (4/3:ℝ)*ε^2 := by rw [he]; ring
    _ < (4/3:ℝ)*(a*ε)^2 := by nlinarith only [mul_lt_mul_of_pos_right hsq (sq_pos_of_pos hε)]
#print axioms gaussian_supercritical_all_viscosities

end ATK.NSSpectralEnergyWindow
