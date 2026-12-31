
import ATK.NSAdaptiveRestartResidual20261230
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry
namespace ATK.NSSpectralEnergyWindow

/-- Actual radial interpolation, retaining both disjoint band masses.
The coefficient is their harmonic product, not the weaker minimum/4. -/
theorem critical_interpolation_harmonic_bands {f : E3 → C3} (hf : Continuous f)
    {C1 C2 C3' : ℝ} (h1 : Cota 3 C1 f) (h2 : Cota 4 C2 f) (h3 : Cota 5 C3' f)
    (hX : 0 < momentPower 1 f) {l r : ℝ} (hlr : l < r)
    {L H : Set E3} (hL : MeasurableSet L) (hH : MeasurableSet H)
    (hLl : ∀ ξ ∈ L, ‖ξ‖ ≤ l) (hHr : ∀ ξ ∈ H, r ≤ ‖ξ‖) :
    let mL := ∫ ξ in L, ‖ξ‖ * ‖f ξ‖^2
    let mH := ∫ ξ in H, ‖ξ‖ * ‖f ξ‖^2
    (Q 1 f)^2 + momentPower 1 f * ((r-l)^2 * mL*mH/(mL+mH)) ≤
      momentPower 1 f * momentPower 3 f := by
  let X := momentPower 1 f
  let E := Q 1 f
  let Y := momentPower 3 f
  let a := E / X
  let g := fun ξ : E3 => ‖ξ‖ * (‖ξ‖ - a)^2 * ‖f ξ‖^2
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
  have hval : (∫ ξ,g ξ) = Y - 2*a*E + a^2*X := by
    have hi := integral_add (hI3.sub (hI2.const_mul (2*a))) (hI1.const_mul (a^2))
    change (∫ ξ : E3, (‖ξ‖^3*‖f ξ‖^2 - (2*a)*(‖ξ‖^(2*1)*‖f ξ‖^2)) +
        a^2*(‖ξ‖^1*‖f ξ‖^2)) =
      (∫ ξ : E3, ‖ξ‖^3*‖f ξ‖^2 - (2*a)*(‖ξ‖^(2*1)*‖f ξ‖^2)) +
      (∫ ξ : E3, a^2*(‖ξ‖^1*‖f ξ‖^2)) at hi
    rw [integral_sub hI3 (hI2.const_mul (2*a)),integral_const_mul,integral_const_mul] at hi
    rw [hge]
    exact hi
  have hval' : X*(∫ ξ,g ξ)=X*Y-E^2 := by
    rw [hval]
    dsimp [a]
    field_simp [show X ≠ 0 from hX.ne'] <;> ring
  let w := fun ξ : E3 => ‖ξ‖*‖f ξ‖^2
  have hw : Integrable w := by simpa [w] using hI1
  let mL := ∫ ξ in L,w ξ
  let mH := ∫ ξ in H,w ξ
  let dL := max 0 (a-l)
  let dH := max 0 (r-a)
  have hL0 : (0:ℝ) ≤ mL := by
    change 0 ≤ ∫ ξ in L,w ξ
    apply MeasureTheory.integral_nonneg
    intro ξ; unfold w; positivity
  have hH0 : (0:ℝ) ≤ mH := by
    change 0 ≤ ∫ ξ in H,w ξ
    apply MeasureTheory.integral_nonneg
    intro ξ; unfold w; positivity
  have hdL : 0≤dL := le_max_left _ _
  have hdH : 0≤dH := le_max_left _ _
  have hsum : r-l ≤ dL+dH := by
    have h1 : a-l≤dL := le_max_right _ _
    have h2 : r-a≤dH := le_max_right _ _
    linarith
  have hI : ∀ B : Set E3, MeasurableSet B → ∀ d : ℝ,
      (∀ ξ ∈ B, d^2 ≤ (‖ξ‖-a)^2) →
      d^2*(∫ ξ in B,w ξ) ≤ ∫ ξ in B,g ξ := by
    intro B hB d hpoint
    calc
      d^2*(∫ ξ in B,w ξ) = ∫ ξ in B,d^2*w ξ := by rw [integral_const_mul]
      _ ≤ ∫ ξ in B,g ξ := by
        refine setIntegral_mono_on (hw.const_mul (d^2)).integrableOn hIg.integrableOn hB ?_
        intro ξ hξ
        have hh := mul_le_mul_of_nonneg_right (hpoint ξ hξ) (show 0 ≤ w ξ by unfold w; positivity)
        unfold g w at *
        nlinarith only [hh]
  have hlow : dL^2*mL ≤ ∫ ξ in L,g ξ := by
    apply hI L hL
    intro ξ hξ
    by_cases ha : a≤l
    · have hz : dL=0 := by unfold dL; rw [max_eq_left (sub_nonpos.mpr ha)]
      rw [hz]; simpa using sq_nonneg (‖ξ‖-a)
    · have hdist : dL≤a-‖ξ‖ := by
        unfold dL
        rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge ha))]
        linarith [hLl ξ hξ]
      have hh := pow_le_pow_left₀ hdL hdist 2
      nlinarith only [hh]
  have hhigh : dH^2*mH ≤ ∫ ξ in H,g ξ := by
    apply hI H hH
    intro ξ hξ
    by_cases ha : r≤a
    · have hz : dH=0 := by unfold dH; rw [max_eq_left (sub_nonpos.mpr ha)]
      rw [hz]; simpa using sq_nonneg (‖ξ‖-a)
    · have hdist : dH≤‖ξ‖-a := by
        unfold dH
        rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge ha))]
        linarith [hHr ξ hξ]
      exact pow_le_pow_left₀ hdH hdist 2
  have hdisj : Disjoint L H := by
    refine Set.disjoint_left.mpr ?_
    intro ξ hξL hξH
    exact (not_le_of_gt hlr) ((hHr ξ hξH).trans (hLl ξ hξL))
  have hunion := setIntegral_union hdisj hH hIg.integrableOn hIg.integrableOn
  have htotal := setIntegral_le_integral (s:=L∪H) hIg (Eventually.of_forall hgn)
  rw [hunion] at htotal
  have hB : mL*dL^2 + mH*dH^2 ≤ ∫ ξ,g ξ := by linarith only [hlow,hhigh,htotal]
  have hsq : (r-l)^2 ≤ (dL+dH)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hlr.le) hsum 2
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hL0 hH0)
  have hident : (mL+mH)*(mL*dL^2+mH*dH^2)-mL*mH*(dL+dH)^2 =
      (mL*dL-mH*dH)^2 := by ring
  have hprod : (r-l)^2*mL*mH ≤ (mL+mH)*(∫ ξ,g ξ) := by
    have hm := mul_le_mul_of_nonneg_left hB (add_nonneg hL0 hH0)
    nlinarith only [hm,hmul,hident,sq_nonneg (mL*dL-mH*dH)]
  have hbound : (r-l)^2*mL*mH/(mL+mH) ≤ ∫ ξ,g ξ := by
    by_cases hz : mL+mH=0
    · rw [hz,_root_.div_zero]
      exact integral_nonneg hgn
    · apply (div_le_iff₀ (lt_of_le_of_ne (add_nonneg hL0 hH0) (Ne.symm hz))).2
      nlinarith only [hprod]
  have hh := mul_le_mul_of_nonneg_left hbound hX.le
  change X*((r-l)^2*mL*mH/(mL+mH)) ≤ X*(∫ ξ,g ξ) at hh
  rw [hval'] at hh
  change E^2 + X*((r-l)^2*mL*mH/(mL+mH)) ≤ X*Y
  linarith only [hh]

#print axioms critical_interpolation_harmonic_bands
/-- Replay the existing global-regularity consumer with the sharper
harmonic band deficit on actual solutions. -/
theorem global_of_uniform_harmonic_band_spread (ν : ℝ) (hν : 0<ν)
    (S : SchwartzMap E3 E3) (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) {τ η l r : ℝ}
    (hτ : τ ∈ Ico 0 T) (hη : 0<η) (hηc : η≤4*π^2*ν)
    (hA0 : 0<Q 0 (v0S S)) (hlr : l < r)
    {L H : Set E3} (hL : MeasurableSet L) (hH : MeasurableSet H)
    (hLl : ∀ ξ ∈ L, ‖ξ‖ ≤ l) (hHr : ∀ ξ ∈ H, r ≤ ‖ξ‖)
    (hspread : ∀ q ∈ Icc 0 τ,
      let f := fun ξ => v (ξ,q)
      let mL := ∫ ξ in L, ‖ξ‖ * ‖f ξ‖^2
      let mH := ∫ ξ in H, ‖ξ‖ * ‖f ξ‖^2
      let δ := (r-l)^2*mL*mH/(mL+mH)
      2*π^5*(momentPower 1 f*momentPower 3 f - momentPower 1 f*δ) ≤
        (4*π^2*ν-η)^2*momentPower 3 f)
    (hbudget : momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν) +
      2*η*((angularCap (4*π^2*ν))^3/(Q 0 (v0S S))^2)*τ) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  by_contra hn
  apply hn
  refine global_of_uniform_spectral_budget_initial_energy ν hν S hdiv hT hv hd hh
    hτ hη hηc hA0 ?_ hbudget
  intro q hq
  have ht : q∈Ico 0 T := ⟨hq.1,hq.2.trans_lt hτ.2⟩
  have h := solF_of_sol hν hT hv hd hh
  obtain ⟨C3,h3⟩ := h.pesos 3
  obtain ⟨C4,h4⟩ := h.pesos 4
  obtain ⟨C5,h5⟩ := h.pesos 5
  have hX := (angularCap_pos (show 0<4*π^2*ν by positivity)).trans
    (failure_strictly_above_angular_cap ν hν S hdiv hT hv hd hh hn ht)
  have hvar := critical_interpolation_harmonic_bands (h.cont_slice (Ico_subset_Icc_self ht))
    (h3 q (Ico_subset_Icc_self ht)) (h4 q (Ico_subset_Icc_self ht)) (h5 q (Ico_subset_Icc_self ht))
    hX hlr hL hH hLl hHr
  have hs := hspread q hq
  dsimp only at hs
  have hp := mul_le_mul_of_nonneg_left hvar (show 0≤2*π^5 by positivity)
  linarith only [hs,hp]


#print axioms global_of_uniform_harmonic_band_spread


end ATK.NSSpectralEnergyWindow
