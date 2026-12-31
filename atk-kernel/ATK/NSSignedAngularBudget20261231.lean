import ATK.NSHarmonicBandEntry20261231
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry
namespace ATK.NSSpectralEnergyWindow

/-- Exact signed upper envelope for the critical production; no pointwise
positive dissipation margin is required. The zero third-moment case is handled
without division. -/
theorem critical_signed_drift {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ ξ, ‖ξ‖^1*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) ≤
      -2*(c*momentPower 3 (fun ξ => v (ξ,t)) -
        criticalK * Q 1 (fun ξ => v (ξ,t))*sqrt (momentPower 3 (fun ξ => v (ξ,t)))) := by
  let Y := momentPower 3 (fun ξ => v (ξ,t))
  let E := Q 1 (fun ξ => v (ξ,t))
  have hY : 0≤Y := momentPower_nonneg _ _
  by_cases hz : Y=0
  · have hr := critical_real_derivative_bound h ht
    change _ ≤ -2*(c-criticalK*sqrt (momentPower 1 (fun ξ => v (ξ,t))))*Y at hr
    change _ ≤ -2*(c*Y-criticalK*E*sqrt Y)
    simp [hz] at hr ⊢
    exact hr
  · have hs : 0<sqrt Y := Real.sqrt_pos.2 (lt_of_le_of_ne hY (Ne.symm hz))
    have hE : 0≤E := Q_nonneg _ _
    let η := c-criticalK*E/sqrt Y
    have hη : η≤c := by
      dsimp [η]
      linarith [div_nonneg (mul_nonneg criticalK_pos.le hE) hs.le]
    have heq : (c-η)^2*Y = 2*π^5*E^2 := by
      dsimp [η]
      rw [show c-(c-criticalK*E/sqrt Y)=criticalK*E/sqrt Y by ring,div_pow,mul_pow,criticalK_sq,Real.sq_sqrt hY]
      field_simp [hz]
    have hb := critical_derivative_of_squared_budget h ht hη heq.ge
    change _ ≤ -2*η*Y at hb
    change _ ≤ -2*(c*Y-criticalK*E*sqrt Y)
    have he : η*Y = c*Y-criticalK*E*sqrt Y := by
      dsimp [η]
      field_simp [hs.ne']
      linear_combination criticalK * E * (Real.sq_sqrt hY)
    linarith only [hb,he]

noncomputable def signedAngularDrift (c : ℝ) (v : E3 × ℝ → C3) (t : ℝ) : ℝ :=
  2*(c*momentPower 3 (fun ξ => v (ξ,t)) -
        criticalK * Q 1 (fun ξ => v (ξ,t))*sqrt (momentPower 3 (fun ξ => v (ξ,t))))

theorem signedAngularDrift_continuousOn {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) : ContinuousOn (signedAngularDrift c v) (Icc 0 T) := by
  have hy : ContinuousOn (fun t => momentPower 3 (fun ξ => v (ξ,t))) (Icc 0 T) :=
    fun t ht => (hasDerivWithinAt_momentPower h 3 ht).continuousWithinAt
  have he : ContinuousOn (fun t => Q 1 (fun ξ => v (ξ,t))) (Icc 0 T) := by
    change ContinuousOn (fun t => momentPower 2 (fun ξ => v (ξ,t))) (Icc 0 T)
    exact fun t ht => (hasDerivWithinAt_momentPower h 2 ht).continuousWithinAt
  unfold signedAngularDrift
  exact continuousOn_const.mul ((continuousOn_const.mul hy).sub
    ((continuousOn_const.mul he).mul (Real.continuous_sqrt.comp_continuousOn hy)))

/-- Integrated actual Fourier drift, preserving adverse time segments as
signed contributions rather than discarding them. -/
theorem angular_drift_budget {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {τ : ℝ} (hτ : τ∈Icc 0 T) :
    momentPower 1 (fun ξ => v (ξ,τ)) + (∫ t in 0..τ, signedAngularDrift c v t) ≤
      momentPower 1 (fun ξ => v (ξ,0)) := by
  let G := signedAngularDrift c v
  let F := fun q => momentPower 1 (fun ξ => v (ξ,q)) + (∫ t in 0..q, G t)
  have hsub : Icc (0:ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have hG : ContinuousOn G (Icc 0 T) := signedAngularDrift_continuousOn h
  have hDeriv (q : ℝ) (hq : q∈Icc 0 τ) :
      HasDerivWithinAt (fun q => ∫ t in 0..q, G t) (G q) (Icc 0 τ) q := by
    have hGc : ContinuousOn G (Icc 0 τ) := hG.mono hsub
    have hi : IntervalIntegrable G volume 0 q := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hq.1]
      exact hGc.mono (Icc_subset_Icc_right hq.2)
    letI : Fact (q∈ Icc (0:ℝ) τ) := ⟨hq⟩
    apply intervalIntegral.integral_hasDerivWithinAt_right hi
    · exact hGc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc q
    · exact hGc q hq
  let F' := fun q => (∫ ξ, ‖ξ‖^1*(2*inner ℝ (v (ξ,q)) (dv c v (ξ,q)))) + G q
  have hd : ∀ q∈Icc 0 τ, HasDerivWithinAt F (F' q) (Icc 0 τ) q := by
    intro q hq
    exact ((hasDerivWithinAt_momentPower h 1 (hsub hq)).mono hsub).add (hDeriv q hq)
  have hn : ∀ q∈Icc 0 τ, F' q≤0 := by
    intro q hq
    have hh := critical_signed_drift h (hsub hq)
    dsimp [F',G,signedAngularDrift]
    linarith only [hh]
  have ha : AntitoneOn F (Icc 0 τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) τ)
      (f' := F') (fun q hq => (hd q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hd q (interior_subset hq)).mono interior_subset
    · intro q hq
      exact hn q (interior_subset hq)
  simpa [F,G] using ha ⟨le_rfl,hτ.1⟩ ⟨hτ.1,le_rfl⟩ hτ.1

theorem global_of_signed_angular_drift_budget (ν : ℝ) (hν : 0<ν)
    (S : SchwartzMap E3 E3) (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) {τ : ℝ}
    (hτ : τ∈Ico 0 T)
    (hb : momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν) +
        (∫ t in 0..τ, signedAngularDrift (4*π^2*ν) v t)) :
    modeloNS.GlobalSmooth (ν,(S:E3→E3)) := by
  have h := solF_of_sol hν hT hv hd hh
  have hle := angular_drift_budget h (Ico_subset_Icc_self hτ)
  have hinit : (fun ξ => v (ξ,0))=(v0S S:E3→C3) := funext fun ξ => sol_zero hT.le hv ξ
  rw [hinit] at hle
  have hcap : momentPower 1 (fun ξ => v (ξ,τ)) ≤ angularCap (4*π^2*ν) := by
    linarith only [hle,hb]
  obtain ⟨q,hq,he⟩ := angular_closed_slice_attains_entry h hτ hcap
  obtain ⟨B,hB⟩ := O3_of_angular_slice ν hν S hdiv hT hv hd hh hq he
  exact global_of_O3_datum ν hν S hdiv ⟨B,hB⟩

#print axioms critical_signed_drift
#print axioms signedAngularDrift_continuousOn
#print axioms angular_drift_budget
#print axioms global_of_signed_angular_drift_budget
end ATK.NSSpectralEnergyWindow
