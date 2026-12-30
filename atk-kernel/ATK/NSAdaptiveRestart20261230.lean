
import ATK.NSAdaptiveAngularResidual20261230
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry
namespace ATK.NSSpectralEnergyWindow

/-- Closed-interval spectral budget for any genuine Fourier datum. -/
theorem attained_entry_of_uniform_budget_gen {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (h : SolF D.c T v) {τ η Ymin : ℝ}
    (hτ : τ ∈ Icc 0 T) (hη : 0<η) (hηc : η≤D.c) (_hYm : 0<Ymin)
    (hmargin : ∀ q ∈ Icc 0 τ,
      2*π^5*(Q 1 (fun ξ => v (ξ,q)))^2 ≤
      (D.c-η)^2*momentPower 3 (fun ξ => v (ξ,q)))
    (hY : ∀ q ∈ Icc 0 τ, Ymin ≤ momentPower 3 (fun ξ => v (ξ,q)))
    (hbudget : momentPower 1 D.v₀ ≤ angularCap (D.c)+2*η*Ymin*τ) :
    momentPower 1 (fun ξ => v (ξ,τ)) ≤ angularCap (D.c) := by
  let c := D.c
  let f := fun q => momentPower 1 (fun ξ => v (ξ,q)) + 2*η*Ymin*q
  let f' := fun q => (∫ ξ, ‖ξ‖^1*(2*inner ℝ (v (ξ,q)) (dv c v (ξ,q)))) + 2*η*Ymin
  have hsub : Icc (0:ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have hder : ∀ q ∈ Icc 0 τ, HasDerivWithinAt f (f' q) (Icc 0 τ) q := by
    intro q hq
    have h1 := hasDerivWithinAt_momentPower h 1 (hsub hq)
    have h2 : HasDerivWithinAt (fun x : ℝ => 2*η*Ymin*x) (2*η*Ymin) (Icc 0 T) q := by
      simpa using ((hasDerivAt_id q).const_mul (2*η*Ymin)).hasDerivWithinAt
    exact (h1.add h2).mono hsub
  have hneg : ∀ q ∈ Icc 0 τ, f' q ≤ 0 := by
    intro q hq
    have hq' := critical_derivative_of_squared_budget h (hsub hq) hηc (hmargin q hq)
    have hm := mul_le_mul_of_nonneg_left (hY q hq) (show 0≤2*η by positivity)
    dsimp [f']
    nlinarith only [hq',hm]
  have hanti : AntitoneOn f (Icc 0 τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) τ)
      (f' := f') (fun q hq => (hder q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hder q (interior_subset hq)).mono interior_subset
    · intro q hq
      exact hneg q (interior_subset hq)
  have hle := hanti ⟨le_rfl,hτ.1⟩ ⟨hτ.1,le_rfl⟩ hτ.1
  have hinit : (fun ξ => v (ξ,0))=(D.v₀) :=
    funext fun ξ => sol_zero h.pos.le hv ξ
  dsimp [f] at hle
  rw [hinit] at hle
  have hcap : momentPower 1 (fun ξ => v (ξ,τ)) ≤ angularCap c := by
    dsimp [c]
    linarith only [hle,hbudget]
  exact hcap

/-- Lower third moment for a supercritical attained slice of any datum. -/
theorem lower_third_moment_above_cap_gen {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (h : SolF D.c T v) (hA0 : 0<Q 0 D.v₀) {t : ℝ} (ht : t∈Icc 0 T)
    (hcap : angularCap (D.c) < momentPower 1 (fun ξ => v (ξ,t))) :
    (angularCap (D.c))^3/(Q 0 D.v₀)^2 ≤ momentPower 3 (fun ξ => v (ξ,t)) := by
  let c := D.c
  let A0 := Q 0 D.v₀
  let f := fun ξ => v (ξ,t)
  let X := momentPower 1 f
  let E := Q 1 f
  let Y := momentPower 3 f
  change angularCap c < X at hcap
  have hcap0 : 0<angularCap c := angularCap_pos (D.hc)
  have hX : 0<X := hcap0.trans hcap
  have hE : 0≤E := Q_nonneg _ _
  have hAanti : AntitoneOn (fun q => Q 0 (fun ξ => v (ξ,q))) (Icc 0 T) := by
    refine antitoneOn_of_deriv (fun q hq => energy_derivative_exact h hq) ?_
    intro q hq
    have hp := mul_nonneg (show 0≤2*c by positivity [D.hc]) (Q_nonneg 1 (fun ξ => v (ξ,q)))
    change -(2*c)*Q 1 (fun ξ => v (ξ,q)) ≤ 0
    linarith
  have hinit : (fun ξ => v (ξ,0))=(D.v₀) :=
    funext fun ξ => sol_zero h.pos.le hv ξ
  have hA : Q 0 f ≤ A0 := by
    have ha := hAanti ⟨le_rfl,h.pos.le⟩ ht ht.1
    change Q 0 f ≤ Q 0 (fun ξ => v (ξ,0)) at ha
    rw [hinit] at ha
    exact ha
  obtain ⟨C3,h3⟩ := h.pesos 3
  obtain ⟨C4,h4⟩ := h.pesos 4
  obtain ⟨C5,h5⟩ := h.pesos 5
  have h1 := angular_energy_interpolation (h.cont_slice ht) (h4 t ht)
  have h2 := critical_interpolation_strict (h.cont_slice ht)
    (h3 t ht) (h4 t ht)
    (h5 t ht) hX
  have h1' : X^2 ≤ A0*E := h1.trans (mul_le_mul_of_nonneg_right hA hE)
  have hsq := pow_le_pow_left₀ (sq_nonneg X) h1' 2
  have hmul := mul_le_mul_of_nonneg_left h2.le (sq_nonneg A0)
  have h4bound : X^4 ≤ A0^2*X*Y := by
    change (X^2)^2 ≤ (A0*E)^2 at hsq
    change A0^2*E^2 ≤ A0^2*(X*Y) at hmul
    nlinarith only [hsq,hmul]
  have h3bound : X^3 ≤ A0^2*Y := by
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad hX
    nlinarith only [h4bound,hbad']
  have hcube := pow_le_pow_left₀ hcap0.le hcap.le 3
  apply (div_le_iff₀ (sq_pos_of_pos hA0)).2
  change angularCap c ^ 3 ≤ Y*A0^2
  linarith only [hcube,h3bound]

/-- Intrinsic adaptive condition on a shifted datum includes the exact
positive right endpoint of its native Picard interval. -/
def AdaptiveRestartCertificate (D : Dado) : Prop :=
  ∃ τ η : ℝ, τ∈Ioc 0 (T₀ D.c D.M₀) ∧
    0<η ∧ η≤D.c ∧ 0<Q 0 D.v₀ ∧
    2*π^5*(adaptiveLimitUpperE D τ)^2 ≤ (D.c-η)^2*adaptiveLimitLowerY D τ ∧
    momentPower 1 D.v₀ ≤ angularCap D.c+2*η*((angularCap D.c)^3/(Q 0 D.v₀)^2)*τ

/-- All weights and symmetry of the shifted datum suffice to construct
an actual Picard entry, including endpoint equality. -/
theorem restart_certificate_attains_entry (D : Dado)
    (hD : DadoSim D) (hwg : ∀ m, ∃ M, Cota m M D.v₀)
    (hc : AdaptiveRestartCertificate D) :
    ∃ w : E3 × ℝ → C3, Sol D (T₀ D.c D.M₀) w ∧
      (∀ p : E3 × ℝ, ip p.1 (w p)=0) ∧
      (∀ ξ t, w (-ξ,t)=cj (w (ξ,t))) ∧
      ∃ q∈Icc 0 (T₀ D.c D.M₀), momentPower 1 (fun ξ => w (ξ,q))≤angularCap D.c := by
  obtain ⟨τ,η,hτ,hη,hηc,hA0,hmargin,hbudget⟩ := hc
  have hT := T₀_pos D.hc D.M₀
  obtain ⟨w,hw,hR,hd,hh⟩ := existe_local_sim D hD.1 hD.2
  have hF := solF_of_sol_gen hT hw hwg hd hh
  refine ⟨w,hw,hd,hh,?_⟩
  by_contra! hn
  have ht : τ∈Icc 0 (T₀ D.c D.M₀) := ⟨hτ.1.le,hτ.2⟩
  have hcap : momentPower 1 (fun ξ => w (ξ,τ))≤angularCap D.c := by
    refine attained_entry_of_uniform_budget_gen hw hF ht hη hηc
      (by positivity [angularCap_pos D.hc]) ?_ ?_ hbudget
    · intro q hq
      obtain ⟨hY,hE⟩ := adaptive_limit_integrated hw hF hR ht hq
      have hE' := pow_le_pow_left₀ (Q_nonneg 1 (fun ξ => w (ξ,q))) hE 2
      have hmul := mul_le_mul_of_nonneg_left hE' (show 0≤2*π^5 by positivity)
      exact hmul.trans (hmargin.trans (mul_le_mul_of_nonneg_left hY (sq_nonneg _)))
    · intro q hq
      have hqT : q∈Icc 0 (T₀ D.c D.M₀) := ⟨hq.1,hq.2.trans hτ.2⟩
      exact lower_third_moment_above_cap_gen hw hF hA0 hqT (hn q hqT)
  exact (not_le_of_gt (hn τ ht)) hcap

/-- A supercritical actual endpoint can be restarted by its certified
adaptive datum. The resulting entry is strictly later than the old horizon
and is preserved by genuine concatenation and local extension. -/
theorem adaptive_restart_extends_entry {D : Dado} {T M : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hM : Cota 4 M (fun ξ => v (ξ,T)))
    (hAbove : angularCap D.c < momentPower 1 (fun ξ => v (ξ,T)))
    (hc : AdaptiveRestartCertificate (shift D hv.cont T M hM)) :
    ∃ T' : ℝ, T+T₀ D.c M<T' ∧ ∃ u : E3 × ℝ → C3,
      Sol D T' u ∧ (∀ p : E3 × ℝ, ip p.1 (u p)=0) ∧ (∀ ξ t, u (-ξ,t)=cj (u (ξ,t))) ∧
      ∃ q∈Ioc T (T+T₀ D.c M), momentPower 1 (fun ξ => u (ξ,q))≤angularCap D.c := by
  let D' := shift D hv.cont T M hM
  let τ := T₀ D.c M
  have hτ : 0<τ := T₀_pos D.hc M
  have hD' : DadoSim D' := ⟨fun ξ => hF.div (ξ,T),fun ξ => hF.herm ξ T⟩
  have hwg : ∀ m, ∃ R, Cota m R D'.v₀ := hF.pesos_slice ⟨hF.pos.le,le_rfl⟩
  obtain ⟨w,hw,hwd,hwh,q,hq,hcap⟩ := restart_certificate_attains_entry D' hD' hwg hc
  have hq' : q∈Icc 0 τ := hq
  have hq0 : 0<q := by
    by_contra! hn
    have hz : q=0 := le_antisymm hn hq'.1
    have hinit : (fun ξ => w (ξ,0))=(fun ξ => v (ξ,T)) :=
      funext fun ξ => sol_zero hτ.le hw ξ
    rw [hz,hinit] at hcap
    exact (not_le_of_gt hAbove) hcap
  let z := cat T v w
  have hz : Sol D (T+τ) z := sol_concat hF.pos.le hτ.le hv hM hw
  have hzd : ∀ p : E3 × ℝ, ip p.1 (z p)=0 := cat_div hF.div hwd
  have hzh : ∀ ξ t,z (-ξ,t)=cj (z (ξ,t)) := cat_herm hF.herm hwh
  have hTτ : 0≤T+τ := by linarith [hF.pos]
  obtain ⟨R,hR⟩ := hz.cota
  let T' := T+τ+T₀ D.c R
  have hT' : T+τ<T' := by dsimp [T']; linarith [T₀_pos D.hc R]
  obtain ⟨u,hu,hud,huh⟩ := ext_step hTτ hz hzd hzh (hR (T+τ))
  have hqT : T+q∈Icc 0 (T+τ) := ⟨by linarith [hF.pos],by linarith [hq'.2]⟩
  have hEq : (fun ξ => u (ξ,T+q))=(fun ξ => w (ξ,q)) := by
    funext ξ
    have huq := (sol_unique hz hu hTτ le_rfl hT'.le ξ (T+q) hqT).symm
    have he : ∀ ξ, w (ξ,0)=v (ξ,T) := fun ξ => sol_zero hτ.le hw ξ
    rw [show z (ξ,T+q)=w (ξ,q) by
      unfold z
      rw [cat_of_ge he (by linarith : T≤T+q),add_sub_cancel_left]] at huq
    exact huq
  refine ⟨T',hT',u,hu,hud,huh,T+q,⟨by linarith, hqT.2⟩,?_⟩
  rw [hEq]
  exact hcap

/-- Restart transport to the original O3 enstrophy consumer. -/
theorem O3_of_adaptive_restart (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T M : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    (hM : Cota 4 M (fun ξ => v (ξ,T)))
    (hAbove : angularCap (4*π^2*ν) < momentPower 1 (fun ξ => v (ξ,T)))
    (hc : AdaptiveRestartCertificate (shift (dadoNS ν hν S) hv.cont T M hM)) :
    ∃ B, ∀ T', modeloNS.SmoothOn (ν,(S:E3→E3)) T' →
      ∀ t ∈ Ico 0 T', modeloNS.enstrophy (ν,(S:E3→E3)) t ≤ B := by
  have hF := solF_of_sol hν hT hv hd hh
  obtain ⟨T',hT',u,hu,hud,huh,q,hq,hcap⟩ := adaptive_restart_extends_entry hv hF hM hAbove hc
  have hq' : q∈Ico 0 T' := ⟨hT.le.trans hq.1.le,hq.2.trans_lt hT'⟩
  have hT'0 : 0<T' := hq'.1.trans_lt hq'.2
  obtain ⟨r,hr,hlt⟩ := angular_closed_slice_attains_entry (solF_of_sol hν hT'0 hu hud huh) hq' hcap
  exact O3_of_angular_slice ν hν S hdiv hT'0 hu hud huh hr hlt

#print axioms attained_entry_of_uniform_budget_gen
#print axioms lower_third_moment_above_cap_gen
#print axioms restart_certificate_attains_entry
#print axioms adaptive_restart_extends_entry
#print axioms O3_of_adaptive_restart
end ATK.NSSpectralEnergyWindow

