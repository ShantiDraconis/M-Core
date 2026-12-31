import ATK.NSPicardDataStability20261230
import ATK.NSSpectralEnergyWindow
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Real Filter Topology Set
open scoped BoundedContinuousFunction
open ATK.LigacaoNS (E3 div modeloNS)
open ATK.NSFourierBase ATK.NSPicard ATK.NSEquacao
namespace ATK.NSSpectralEnergyWindow

theorem momentPower_one_unw_upper (F H : X) (t : ℝ) :
    momentPower 1 (fun ξ => unw H (ξ,t)) - momentPower 1 (fun ξ => unw F (ξ,t)) ≤
      (‖F‖+‖H‖)*‖H-F‖*Kp 7 := by
  let f := fun ξ : E3 => unw F (ξ,t)
  let g := fun ξ : E3 => unw H (ξ,t)
  let C := (‖F‖+‖H‖)*‖H-F‖
  have hC : 0≤C := by dsimp [C]; positivity
  have h3 (U : X) : Cota 3 ‖U‖ (fun ξ => unw U (ξ,t)) := by
    intro ξ
    calc
      _ ≤ ‖unw U (ξ,t)‖*(1+‖ξ‖)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) (by decide : (3:ℕ)≤4)) (norm_nonneg _)
      _ ≤ _ := cota_unw U t ξ
  have hIf : Integrable (fun ξ => ‖ξ‖^1*‖f ξ‖^2) :=
    momentPower_integrable ((continuous_unw F).comp (by fun_prop)) 1 (h3 F)
  have hIg : Integrable (fun ξ => ‖ξ‖^1*‖g ξ‖^2) :=
    momentPower_integrable ((continuous_unw H).comp (by fun_prop)) 1 (h3 H)
  have hpoint (ξ : E3) : ‖ξ‖^1*‖g ξ‖^2-‖ξ‖^1*‖f ξ‖^2 ≤ C*((1+‖ξ‖)^7)⁻¹ := by
    let w := ((1+‖ξ‖)^4)⁻¹
    have hw : 0≤w := by dsimp [w]; positivity
    have hf : ‖f ξ‖ ≤ ‖F‖*w := (cota_unw F t).le_inv ξ
    have hg : ‖g ξ‖ ≤ ‖H‖*w := (cota_unw H t).le_inv ξ
    have hd : ‖g ξ-f ξ‖ ≤ ‖H-F‖*w := by
      have hh := (cota_unw (H-F) t).le_inv ξ
      rw [unw_sub] at hh
      exact hh
    have hnorm : ‖g ξ‖-‖f ξ‖ ≤ ‖g ξ-f ξ‖ := by
      have hh := norm_add_le (g ξ-f ξ) (f ξ)
      rw [sub_add_cancel] at hh
      linarith
    have hsum : ‖g ξ‖+‖f ξ‖ ≤ (‖F‖+‖H‖)*w := by nlinarith only [hf,hg]
    have hsq : ‖g ξ‖^2-‖f ξ‖^2 ≤ (‖H-F‖*w)*((‖F‖+‖H‖)*w) := by
      calc
        _ = (‖g ξ‖-‖f ξ‖)*(‖g ξ‖+‖f ξ‖) := by ring
        _ ≤ ‖g ξ-f ξ‖*(‖g ξ‖+‖f ξ‖) := mul_le_mul_of_nonneg_right hnorm (by positivity)
        _ ≤ _ := mul_le_mul hd hsum (by positivity) (by positivity)
    have hweight : ‖ξ‖*w^2 ≤ ((1+‖ξ‖)^7)⁻¹ := by
      calc
        _ ≤ (1+‖ξ‖)*w^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = _ := by dsimp [w]; field_simp <;> ring
    simp only [pow_one,←mul_sub]
    calc
      _ ≤ ‖ξ‖*((‖H-F‖*w)*((‖F‖+‖H‖)*w)) := mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      _ = C*(‖ξ‖*w^2) := by dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hweight hC
  change (∫ ξ, ‖ξ‖^1*‖g ξ‖^2)-(∫ ξ, ‖ξ‖^1*‖f ξ‖^2) ≤ C*Kp 7
  rw [←integral_sub hIg hIf]
  calc
    _ ≤ ∫ ξ : E3, C*((1+‖ξ‖)^7)⁻¹ :=
      integral_mono (hIg.sub hIf) ((integrable_inv_pow (m:=7) (by decide)).const_mul C) hpoint
    _ = _ := by rw [integral_const_mul]; rfl

#print axioms momentPower_one_unw_upper

open scoped SchwartzMap
open ATK.Conditional.NavierStokes

theorem O3_of_near_certified_picard_data (ν : ℝ) (hν : 0<ν)
    (S₁ : SchwartzMap E3 E3) (hdiv : ∀ x, div S₁ x=0)
    (D E : Dado) (hc : D.c=E.c) (hEc : E.c=4*π^2*ν)
    (hEv : E.v₀=v0S S₁)
    {T R M : ℝ} (hT : 0<T)
    (hR : 2*E.M₀ ≤ R)
    (hδ : 128*π*Kp 4*R*sqrt (T/D.c) ≤ 1/2)
    (hM : Cota 4 M (D.v₀-E.v₀))
    (F : X) (hF : ‖F‖≤R) (hfix : Φ D hT.le F = F)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T)
    (hmargin : momentPower 1 (fun ξ => unw F (ξ,t₀)) + 4*R*M*Kp 7 < angularCap (4*π^2*ν)) :
    ∃ B, ∀ T', modeloNS.SmoothOn (ν,(S₁:E3→E3)) T' →
      ∀ t ∈ Ico 0 T', modeloNS.enstrophy (ν,(S₁:E3→E3)) t ≤ B := by
  have hδE : 128*π*Kp 4*R*sqrt (T/E.c) ≤ 1/2 := by simpa only [hc] using hδ
  obtain ⟨H,hHR,hHfix⟩ := ponto_fixo E hT.le hR hδE
  have hd : dist F H ≤ 2*M :=
    fixedpoint_data_stability D E hT.le hc hM hδ hF hHR hfix hHfix
  have hdiff : ‖H-F‖ ≤ 2*M := by rw [←dist_eq_norm,dist_comm]; exact hd
  have hm := momentPower_one_unw_upper F H t₀
  have hM0 := Cota.nonneg hM
  have hR0 : 0≤R := (norm_nonneg F).trans hF
  have hK := Kp_nonneg 7
  have herr : (‖F‖+‖H‖)*‖H-F‖*Kp 7 ≤ 4*R*M*Kp 7 := by
    calc
      _ ≤ (R+R)*(2*M)*Kp 7 := by gcongr
      _ = _ := by ring
  have hentry : momentPower 1 (fun ξ => unw H (ξ,t₀)) < angularCap (4*π^2*ν) := by linarith
  have hsol : Sol E T (unw H) :=
    ⟨continuous_unw H,⟨‖H‖,cota_unw H⟩,unw_eq_duh E hT.le hHfix⟩
  have hsol' : Sol (dadoNS ν hν S₁) T (unw H) :=
    sol_change_data (show E.c=(dadoNS ν hν S₁).c from hEc)
      (show E.v₀=(dadoNS ν hν S₁).v₀ from hEv) hsol
  have hdivH := ip_sol_eq_zero hsol' (ip_v0 S₁ hdiv)
  have hhermE : ∀ ξ,E.v₀ (-ξ)=cj (E.v₀ ξ) := by rw [hEv]; exact herm_v0 S₁
  have hSH : ATK.NSPicard.S H = H :=
    ponto_fixo_unico E hT.le hδE ((norm_S_le H).trans hHR) hHR
      (by rw [Φ_S E hT.le hhermE,hHfix]) hHfix
  have hherm : ∀ ξ t, unw H (-ξ,t)=cj (unw H (ξ,t)) := by
    intro ξ t
    have h := unw_S H (-ξ) t
    rw [hSH,neg_neg] at h
    exact h
  exact O3_of_angular_slice ν hν S₁ hdiv hT hsol' hdivH hherm ht₀ hentry

theorem global_of_O3_datum (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0)
    (hO3 : ∃ B, ∀ T', modeloNS.SmoothOn (ν,(S:E3→E3)) T' →
      ∀ t ∈ Ico 0 T', modeloNS.enstrophy (ν,(S:E3→E3)) t ≤ B) :
    modeloNS.GlobalSmooth (ν,(S:E3→E3)) := by
  obtain ⟨B,hB⟩ := hO3
  by_contra hn
  obtain ⟨T',_,hS,hblow⟩ := (EnstrophyBlowupCriterion_iff_classical modeloNS).mp ATK.NSCriterio.criterio
    (ν,(S : E3 → E3)) ⟨hν,⟨S,rfl⟩,hdiv⟩ hn
  obtain ⟨q',hq',hlt⟩ := hblow B
  exact (not_lt_of_ge (hB T' hS q' hq')) hlt

theorem gaussian_v0_scale (a b : ℝ) (ξ : E3) :
    v0S (gaussianSwirl (a*b)) ξ = a • v0S (gaussianSwirl b) ξ := by
  ext j
  simp only [PiLp.smul_apply,gaussianSwirl_fourier_component]
  fin_cases j <;> simp [Complex.ofReal_mul,Complex.real_smul] <;> ring

#print axioms O3_of_near_certified_picard_data
#print axioms global_of_O3_datum
#print axioms gaussian_v0_scale
theorem gaussian_supercritical_open_family :
    ∃ η : ℝ, 0<η ∧ ∀ a ∈ Ioo (1:ℝ) (1+η),
      let S := gaussianSwirl (a*sqrt (6/π))
      angularCap (4*π^2*1) < momentPower 1 (v0S S) ∧
        modeloNS.GlobalSmooth (1,(S:E3→E3)) := by
  let ε := sqrt (6/π)
  let S₀ := gaussianSwirl ε
  have hν : 0<(1:ℝ) := by norm_num
  let D := dadoNS 1 hν S₀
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
  have hcap : momentPower 1 (v0S S₀)=angularCap (4*π^2*1) := by
    rw [angularCap_physical]
    simpa only [one_pow,mul_one] using gaussianSwirl_exact_angular_boundary.2.2.1
  have hin : (fun ξ => unw F (ξ,0))=(v0S S₀:E3→C3) := funext fun ξ => sol_zero hT.le hsol ξ
  obtain ⟨t₀,ht₀,hentry⟩ := angular_closed_slice_attains_entry hsolF
    (show (0:ℝ)∈Ico 0 T from ⟨le_rfl,hT⟩) (by rw [hin,hcap])
  let X₀ := momentPower 1 (fun ξ => unw F (ξ,t₀))
  let K := 4*R*D.M₀*Kp 7
  have hK : 0≤K := by dsimp [K]; positivity [Kp_nonneg 7,hM0,hRpos]
  let η := min 1 ((angularCap (4*π^2*1)-X₀)/(2*(K+1)))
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
  have hmargin : X₀+4*R*(|1-a| *D.M₀)*Kp 7 < angularCap (4*π^2*1) := by
    rw [abs_of_nonpos (by linarith [ha.1])]
    have h₁ : (a-1)*K≤η*K := mul_le_mul_of_nonneg_right (by linarith [ha.2]) hK
    have h₂ : η*(2*(K+1)) ≤ angularCap (4*π^2*1)-X₀ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h₃ : η*K < η*(2*(K+1)) := mul_lt_mul_of_pos_left (by linarith) hη
    have h₄ := lt_of_le_of_lt h₁ (h₃.trans_le h₂)
    dsimp [K] at h₄
    nlinarith only [h₄]
  have hO3 := O3_of_near_certified_picard_data 1 hν S₁ (gaussianSwirl_div_free (a*ε)) D E rfl
    (show E.c=4*π^2*1 from rfl) hEv hT hRE hδ (scaleDado_diff D a) F hFR hfix ht₀ hmargin
  refine ⟨?_,global_of_O3_datum 1 hν S₁ (gaussianSwirl_div_free (a*ε)) hO3⟩
  change angularCap (4*π^2*1)<momentPower 1 (v0S S₁)
  unfold momentPower
  simp only [pow_one]
  rw [gaussianSwirl_critical_exact,angularCap_physical]
  have he : ε^2=6/π := Real.sq_sqrt (by positivity)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hsq : 1<a^2 := by nlinarith [ha.1]
  calc
    _ = (4/3:ℝ)*ε^2 := by rw [he]; ring
    _ < (4/3:ℝ)*(a*ε)^2 := by nlinarith only [mul_lt_mul_of_pos_right hsq (sq_pos_of_pos hε)]
#print axioms gaussian_supercritical_open_family

end ATK.NSSpectralEnergyWindow
