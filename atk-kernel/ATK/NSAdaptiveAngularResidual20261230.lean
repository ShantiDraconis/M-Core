
import ATK.NSMinimalAngularResidual
import ATK.NSPicardAdaptiveFeedback20261230
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry
namespace ATK.NSSpectralEnergyWindow

/-- Extract the actual finite-time slice from the already derived
spectral derivative inequality, independently of the global target. -/
theorem attained_entry_of_uniform_spectral_budget (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (_hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) {τ η Ymin : ℝ}
    (hτ : τ ∈ Ico 0 T) (hη : 0<η) (hηc : η≤4*π^2*ν) (_hYm : 0<Ymin)
    (hmargin : ∀ q ∈ Icc 0 τ,
      2*π^5*(Q 1 (fun ξ => v (ξ,q)))^2 ≤
      (4*π^2*ν-η)^2*momentPower 3 (fun ξ => v (ξ,q)))
    (hY : ∀ q ∈ Icc 0 τ, Ymin ≤ momentPower 3 (fun ξ => v (ξ,q)))
    (hbudget : momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν)+2*η*Ymin*τ) :
    momentPower 1 (fun ξ => v (ξ,τ)) ≤ angularCap (4*π^2*ν) := by
  let c := 4*π^2*ν
  have h := solF_of_sol hν hT hv hd hh
  let f := fun q => momentPower 1 (fun ξ => v (ξ,q)) + 2*η*Ymin*q
  let f' := fun q => (∫ ξ, ‖ξ‖^1*(2*inner ℝ (v (ξ,q)) (dv c v (ξ,q)))) + 2*η*Ymin
  have hsub : Icc (0:ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2.le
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
  have hinit : (fun ξ => v (ξ,0))=(v0S S:E3 → C3) :=
    funext fun ξ => sol_zero hT.le hv ξ
  dsimp [f] at hle
  rw [hinit] at hle
  have hcap : momentPower 1 (fun ξ => v (ξ,τ)) ≤ angularCap c := by
    dsimp [c]
    linarith only [hle,hbudget]
  exact hcap

/-- Use the supercritical slice itself, rather than a global failure
assumption, to derive the lower third-moment budget. -/
theorem lower_third_moment_above_angular_cap (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (_hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    (hA0 : 0<Q 0 (v0S S)) {t : ℝ} (ht : t∈Ico 0 T)
    (hcap : angularCap (4*π^2*ν) < momentPower 1 (fun ξ => v (ξ,t))) :
    (angularCap (4*π^2*ν))^3/(Q 0 (v0S S))^2 ≤ momentPower 3 (fun ξ => v (ξ,t)) := by
  let c := 4*π^2*ν
  let A0 := Q 0 (v0S S)
  let f := fun ξ => v (ξ,t)
  let X := momentPower 1 f
  let E := Q 1 f
  let Y := momentPower 3 f
  have h := solF_of_sol hν hT hv hd hh
  change angularCap c < X at hcap
  have hcap0 : 0<angularCap c := angularCap_pos (by dsimp [c]; positivity)
  have hX : 0<X := hcap0.trans hcap
  have hE : 0≤E := Q_nonneg _ _
  have hAanti : AntitoneOn (fun q => Q 0 (fun ξ => v (ξ,q))) (Icc 0 T) := by
    refine antitoneOn_of_deriv (fun q hq => energy_derivative_exact h hq) ?_
    intro q hq
    have hp := mul_nonneg (show 0≤2*c by dsimp [c]; positivity) (Q_nonneg 1 (fun ξ => v (ξ,q)))
    change -(2*c)*Q 1 (fun ξ => v (ξ,q)) ≤ 0
    linarith
  have hinit : (fun ξ => v (ξ,0))=(v0S S:E3 → C3) :=
    funext fun ξ => sol_zero hT.le hv ξ
  have hA : Q 0 f ≤ A0 := by
    have ha := hAanti ⟨le_rfl,hT.le⟩ (Ico_subset_Icc_self ht) ht.1
    change Q 0 f ≤ Q 0 (fun ξ => v (ξ,0)) at ha
    rw [hinit] at ha
    exact ha
  obtain ⟨C3,h3⟩ := h.pesos 3
  obtain ⟨C4,h4⟩ := h.pesos 4
  obtain ⟨C5,h5⟩ := h.pesos 5
  have h1 := angular_energy_interpolation (h.cont_slice (Ico_subset_Icc_self ht)) (h4 t (Ico_subset_Icc_self ht))
  have h2 := critical_interpolation_strict (h.cont_slice (Ico_subset_Icc_self ht))
    (h3 t (Ico_subset_Icc_self ht)) (h4 t (Ico_subset_Icc_self ht))
    (h5 t (Ico_subset_Icc_self ht)) hX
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

/-- The exact intrinsic adaptive fixed-point criterion is expressed only
through initial datum, viscosity and an actual Picard horizon. -/
def AdaptiveAngularCertificate (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3) : Prop :=
  ∃ τ η : ℝ, τ∈Ico 0 (T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀) ∧
    0<η ∧ η≤4*π^2*ν ∧ 0<Q 0 (v0S S) ∧
    2*π^5*(adaptiveLimitUpperE (dadoNS ν hν S) τ)^2 ≤
      (4*π^2*ν-η)^2*adaptiveLimitLowerY (dadoNS ν hν S) τ ∧
    momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν) +
      2*η*((angularCap (4*π^2*ν))^3/(Q 0 (v0S S))^2)*τ

/-- No global theorem as a premise: the adaptive bracket and the actual
Picard trajectory force an attained closed angular slice, exactly the
witness required by MinimalAngularResidual. -/
theorem adaptive_certificate_produces_entry (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) (hc : AdaptiveAngularCertificate ν hν S) :
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap (4*π^2*ν) := by
  obtain ⟨τ,η,hτ,hη,hηc,hA0,hmargin,hbudget⟩ := hc
  let D := dadoNS ν hν S
  let T := T₀ D.c D.M₀
  have hT : 0<T := T₀_pos D.hc D.M₀
  obtain ⟨v,hv,hR,hd,hh⟩ := existe_local_sim D (ip_v0 S hdiv) (herm_v0 S)
  have hF := solF_of_sol hν hT hv hd hh
  refine ⟨T,hT,v,hv,hd,hh,?_⟩
  by_contra! hn
  have hcap : momentPower 1 (fun ξ => v (ξ,τ)) ≤ angularCap (4*π^2*ν) := by
    refine attained_entry_of_uniform_spectral_budget ν hν S hdiv hT hv hd hh
      hτ hη hηc (by positivity [angularCap_pos (show 0<4*π^2*ν by positivity)]) ?_ ?_ hbudget
    · intro q hq
      obtain ⟨hY,hE⟩ := adaptive_limit_integrated hv hF hR (Ico_subset_Icc_self hτ) hq
      have hE' := pow_le_pow_left₀ (Q_nonneg 1 (fun ξ => v (ξ,q))) hE 2
      have hmul := mul_le_mul_of_nonneg_left hE' (show 0≤2*π^5 by positivity)
      exact hmul.trans (hmargin.trans (mul_le_mul_of_nonneg_left hY (sq_nonneg _)))
    · intro q hq
      have hqT : q∈Ico 0 T := ⟨hq.1,hq.2.trans_lt hτ.2⟩
      exact lower_third_moment_above_angular_cap ν hν S hdiv hT hv hd hh hA0 hqT (hn q hqT)
  exact (not_le_of_gt (hn τ hτ)) hcap

theorem O3_of_adaptive_certificate (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) (hc : AdaptiveAngularCertificate ν hν S) :
    ∃ B, ∀ T', modeloNS.SmoothOn (ν,(S:E3→E3)) T' →
      ∀ t ∈ Ico 0 T', modeloNS.enstrophy (ν,(S:E3→E3)) t ≤ B := by
  obtain ⟨T,hT,v,hv,hd,hh,t,ht,hcap⟩ := adaptive_certificate_produces_entry ν hν S hdiv hc
  obtain ⟨q,hq,hlt⟩ := angular_closed_slice_attains_entry (solF_of_sol hν hT hv hd hh) ht hcap
  exact O3_of_angular_slice ν hν S hdiv hT hv hd hh hq hlt

/-- The remaining class is an intersection of the previous residual
with the complement of the independently solved adaptive certificate. -/
def MinimalAdaptiveAngularResidual : Prop :=
  ∀ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3), (∀ x, div S x=0) →
    ¬ PicardAngularCertificate ν hν S →
    angularCap (4*π^2*ν) < momentPower 1 (v0S S) →
    ¬ AdaptiveAngularCertificate ν hν S →
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap (4*π^2*ν)

/-- The old exact consumer is recovered by a proof of its missing branch,
not by assuming or weakening its witness. -/
theorem minimal_angular_iff_adaptive_residual :
    MinimalAngularResidual ↔ MinimalAdaptiveAngularResidual := by
  constructor
  · intro h ν hν S hdiv hp ha _
    exact h ν hν S hdiv hp ha
  · intro h ν hν S hdiv hp ha
    by_cases hc : AdaptiveAngularCertificate ν hν S
    · exact adaptive_certificate_produces_entry ν hν S hdiv hc
    · exact h ν hν S hdiv hp ha hc

theorem O3_iff_minimal_adaptive_residual :
    EnstrophyAPrioriBoundQ modeloNS ↔ MinimalAdaptiveAngularResidual :=
  O3_iff_minimal_angular_residual.trans minimal_angular_iff_adaptive_residual

#print axioms attained_entry_of_uniform_spectral_budget
#print axioms lower_third_moment_above_angular_cap
#print axioms adaptive_certificate_produces_entry
#print axioms O3_of_adaptive_certificate
#print axioms minimal_angular_iff_adaptive_residual
#print axioms O3_iff_minimal_adaptive_residual
end ATK.NSSpectralEnergyWindow

