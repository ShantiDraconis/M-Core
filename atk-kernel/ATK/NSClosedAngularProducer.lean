import ATK.NSSpectralEnergyWindow

set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory Real Set Filter Topology
open scoped ContDiff SchwartzMap InnerProductSpace
open ATK.LigacaoNS (E3 div modeloNS)
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos ATK.NSEquacao
open ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia (Q Q_nonneg)
open ATK.NSEnergySafeEntry
open ATK.Conditional.NavierStokes

namespace ATK.NSSpectralEnergyWindow

/-- The attained product of the two genuine energy moments controls the
whole critical moment, including the exact closed boundary. -/
theorem angular_product_closed_entry {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t ∈ Ico 0 T)
    (hprod : Q 0 (fun ξ => v (ξ,t)) * Q 1 (fun ξ => v (ξ,t)) ≤ (angularCap c)^2) :
    ∃ q ∈ Ico 0 T, momentPower 1 (fun ξ => v (ξ,q)) < angularCap c := by
  obtain ⟨C,hC⟩ := h.pesos 4
  have ht' := Ico_subset_Icc_self ht
  have hi := angular_energy_interpolation (h.cont_slice ht') (hC t ht')
  have hp : momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap c := by
    exact (sq_le_sq₀ (momentPower_nonneg _ _) (angularCap_pos h.hc).le).mp (hi.trans hprod)
  exact angular_closed_slice_attains_entry h ht hp

/-- A closed angular window produces an actual attained critical slice.
No failure/global smoothness hypothesis is used. -/
theorem entry_of_angular_window_closed_exact {c T : ℝ} {v : E3 × ℝ → C3} (h : SolF c T v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s<t) (ht : t<T)
    (hbudget : (Q 0 (fun ξ => v (ξ,s)))^2 ≤
      (Q 0 (fun ξ => v (ξ,t)))^2 + 4*c*(angularCap c)^2*(t-s)) :
    ∃ q ∈ Ico 0 T, momentPower 1 (fun ξ => v (ξ,q)) < angularCap c := by
  by_contra! hn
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
  have hneg : ∀ q ∈ Icc s t, f' q < 0 := by
    intro q hq
    have hq' : q∈Ico 0 T := ⟨hs.trans hq.1,hq.2.trans_lt ht⟩
    have hcap : angularCap c < momentPower 1 (fun ξ => v (ξ,q)) := by
      by_contra! hh
      obtain ⟨r,hr,hlt⟩ := angular_closed_slice_attains_entry h hq' hh
      exact not_lt_of_ge (hn r hr) hlt
    obtain ⟨C,hC⟩ := h.pesos 4
    have hi := angular_energy_interpolation (h.cont_slice (hsub hq)) (hC q (hsub hq))
    have hsq := pow_lt_pow_left₀ hcap (angularCap_pos h.hc).le (by decide : (2:ℕ)≠0)
    have hprod : (angularCap c)^2 < a q*b q := hsq.trans_le hi
    have hm := mul_lt_mul_of_pos_left hprod (show 0<4*c by positivity [h.hc])
    dsimp [f']
    linarith
  have hanti : StrictAntiOn f (Icc s t) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc s t)
      (f' := f') (fun q hq => (hderiv q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hderiv q (interior_subset hq)).mono interior_subset
    · intro q hq
      exact hneg q (interior_subset hq)
  have hlt := hanti ⟨le_rfl,hst.le⟩ ⟨hst.le,le_rfl⟩ hst
  dsimp [f] at hlt
  change a s^2 ≤ a t^2 + 4*c*(angularCap c)^2*(t-s) at hbudget
  linarith

/-- This direct native producer feeds the original enstrophy consumer,
rather than importing the desired global solution as a premise. -/
theorem O3_of_angular_product_closed (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) {T : ℝ} (hT : 0 < T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p) = 0)
    (hh : ∀ ξ t, v (-ξ,t) = cj (v (ξ,t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T)
    (hentry : Q 0 (fun ξ => v (ξ,t₀)) * Q 1 (fun ξ => v (ξ,t₀)) ≤
      (angularCap (4*π^2*ν))^2) :
    ∃ B, ∀ T', modeloNS.SmoothOn (ν,(S : E3 → E3)) T' →
      ∀ t ∈ Ico 0 T', modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B := by
  obtain ⟨q,hq,hlt⟩ := angular_product_closed_entry
    (solF_of_sol hν hT hv hd hh) ht₀ hentry
  exact O3_of_angular_slice ν hν S hdiv hT hv hd hh hq hlt

/-- At the endpoint, Picard existence can be extended a strictly positive
time using its actual weight-4 bound. Thus equality at T₀ is admissible. -/
theorem ext_picard_strictly_beyond {D : Dado} (hD : DadoSim D) :
    ∃ T : ℝ, T₀ D.c D.M₀ < T ∧ Ext D T := by
  obtain ⟨v,hv,hd,hh⟩ := ext_local hD
  obtain ⟨R,hR⟩ := hv.cota
  have hT := T₀_pos D.hc D.M₀
  refine ⟨T₀ D.c D.M₀ + T₀ D.c R, ?_, ?_⟩
  · linarith [T₀_pos D.hc R]
  · exact ext_step hT.le hv hd hh (hR _)

/-- An intrinsic interval certificate on the whole Picard interval. The
positive-time restriction is explicit; no band/margin parameter remains. -/
def PicardAngularCertificate (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3) : Prop :=
  ∃ t : ℝ, t ∈ Ioc 0 (T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀) ∧
    (Q 0 (v0S S))^2 ≤ (integratedSpectralFloor (dadoNS ν hν S) t)^2+
        4*(4*π^2*ν)*(angularCap (4*π^2*ν))^2*t

theorem integrated_old_implies_angular (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (h : PicardIntegratedCertificate ν hν S) : PicardAngularCertificate ν hν S := by
  obtain ⟨t,ht,hbudget⟩ := h
  have ht0 : 0<t := by
    by_contra! hn
    have he : t=0 := le_antisymm hn ht.1
    subst t
    rw [integrated_floor_initial] at hbudget
    simp [dadoNS] at hbudget
  refine ⟨t,⟨ht0,ht.2.le⟩,?_⟩
  let c := 4*π^2*ν
  have hc : 0<c := by positivity
  have hsq := pow_le_pow_left₀ (κ_pos hc).le (kappa_lt_angularCap hc).le 2
  have hfac := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (show 0≤4*c by positivity)) ht.1
  dsimp [c] at hfac
  linarith only [hbudget, hfac]

theorem angular_safe_picard_certificate (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hreach : angularSafeTime (4*π^2*ν) (Q 0 (v0S S)) ≤
      T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀) : PicardAngularCertificate ν hν S := by
  let D := dadoNS ν hν S
  let T := T₀ D.c D.M₀
  let c := 4*π^2*ν
  have hc : 0<c := by positivity
  have hT : 0<T := T₀_pos D.hc D.M₀
  refine ⟨T,⟨hT,le_rfl⟩,?_⟩
  have hp : 0<4*c*(angularCap c)^2 := by positivity [angularCap_pos hc]
  have hq : (Q 0 (v0S S))^2 ≤ T * (4*c*(angularCap c)^2) := by
    exact (div_le_iff₀ hp).mp hreach
  change (Q 0 (v0S S))^2 ≤ (integratedSpectralFloor D T)^2 + 4*c*(angularCap c)^2*T
  nlinarith only [hq,sq_nonneg (integratedSpectralFloor D T)]

/-- Real frequency-dependent lower floor, genuine extended Picard solution,
and the closed angular window together produce a strict entry certificate. -/
theorem picard_angular_produces_entry (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) (h : PicardAngularCertificate ν hν S) :
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap (4*π^2*ν) := by
  obtain ⟨t,ht,hbudget⟩ := h
  let D := dadoNS ν hν S
  have hD : DadoSim D := ⟨ip_v0 S hdiv,herm_v0 S⟩
  obtain ⟨T,hT,v,hv,hd,hh⟩ := ext_picard_strictly_beyond hD
  have htT : t<T := ht.2.trans_lt hT
  have hT0 : 0<T := ht.1.trans htT
  have hF := solF_of_sol hν hT0 hv hd hh
  have hlow := kinetic_floor_integrated hv hF (show t∈Icc 0 T from ⟨ht.1.le,htT.le⟩)
  have hlow' := pow_le_pow_left₀ (integrated_floor_nonneg D t) hlow 2
  have hinit : (fun ξ => v (ξ,0))=(v0S S : E3 → C3) := funext fun ξ => sol_zero hT0.le hv ξ
  have hb : (Q 0 (fun ξ => v (ξ,0)))^2 ≤ (Q 0 (fun ξ => v (ξ,t)))^2 +
      4*(4*π^2*ν)*(angularCap (4*π^2*ν))^2*(t-0) := by
    rw [hinit,sub_zero]
    linarith
  obtain ⟨q,hq,he⟩ := entry_of_angular_window_closed_exact hF le_rfl ht.1 htT hb
  exact ⟨T,hT0,v,hv,hd,hh,q,hq,he.le⟩

/-- Original O3 consumer: use the independently attained strict entry. -/
theorem O3_of_picard_angular (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) (h : PicardAngularCertificate ν hν S) :
    ∃ B, ∀ T', modeloNS.SmoothOn (ν,(S:E3→E3)) T' →
      ∀ t ∈ Ico 0 T', modeloNS.enstrophy (ν,(S:E3→E3)) t ≤ B := by
  obtain ⟨T,hT,v,hv,hd,hh,t,ht,he⟩ := picard_angular_produces_entry ν hν S hdiv h
  obtain ⟨q,hq,hqcap⟩ := angular_closed_slice_attains_entry (solF_of_sol hν hT hv hd hh) ht he
  exact O3_of_angular_slice ν hν S hdiv hT hv hd hh hq hqcap

/-- Genuine residual after the larger angular budget including endpoint.
The Picard-safe-time inequality is now derivable and is not stored twice. -/
def HighDataNoAngularPicard : Prop :=
  ∀ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3), (∀ x, div S x=0) →
    (S : E3 → E3) ≠ (fun _ => 0) →
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S →
    ¬ PicardAngularCertificate ν hν S →
    angularCap (4*π^2*ν) < momentPower 1 (v0S S) →
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap (4*π^2*ν)

theorem no_angular_picard_iff_above_cap : HighDataNoAngularPicard ↔ HighDataAboveAngularCap := by
  constructor
  · intro h ν hν S hdiv hz hs ht hi hcap
    by_cases ha : PicardAngularCertificate ν hν S
    · exact picard_angular_produces_entry ν hν S hdiv ha
    · exact h ν hν S hdiv hz hs ha hcap
  · intro h ν hν S hdiv hz hs ha hcap
    have hT : T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ <
        angularSafeTime (4*π^2*ν) (Q 0 (v0S S)) := by
      by_contra! hn
      exact ha (angular_safe_picard_certificate ν hν S hn)
    have hA : Q 0 (v0S S) ≠ 0 := by
      intro he
      have hz' : angularSafeTime (4*π^2*ν) (Q 0 (v0S S)) = 0 := by simp [angularSafeTime,he]
      rw [hz'] at hT
      exact not_lt_of_ge (T₀_pos (dadoNS ν hν S).hc _).le hT
    have hcomp := angularSafeTime_lt_old (show 0<4*π^2*ν by positivity) hA
    have hnon := safeTime_nonneg (c:=4*π^2*ν) (A:=Q 0 (v0S S)) (by positivity)
    have hT' : T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ <
        safeTime (4*π^2*ν) (Q 0 (v0S S)) := hT.trans (hcomp.trans_le (by linarith))
    exact h ν hν S hdiv hz hs hT' (fun hi => ha (integrated_old_implies_angular ν hν S hi)) hcap

theorem O3_iff_no_angular_picard : EnstrophyAPrioriBoundQ modeloNS ↔ HighDataNoAngularPicard :=
  O3_iff_above_angular_cap.trans no_angular_picard_iff_above_cap.symm

end ATK.NSSpectralEnergyWindow
#print axioms ATK.NSSpectralEnergyWindow.angular_product_closed_entry
#print axioms ATK.NSSpectralEnergyWindow.entry_of_angular_window_closed_exact
#print axioms ATK.NSSpectralEnergyWindow.O3_of_angular_product_closed
#print axioms ATK.NSSpectralEnergyWindow.ext_picard_strictly_beyond
#print axioms ATK.NSSpectralEnergyWindow.PicardAngularCertificate
#print axioms ATK.NSSpectralEnergyWindow.integrated_old_implies_angular
#print axioms ATK.NSSpectralEnergyWindow.angular_safe_picard_certificate
#print axioms ATK.NSSpectralEnergyWindow.picard_angular_produces_entry
#print axioms ATK.NSSpectralEnergyWindow.O3_of_picard_angular
#print axioms ATK.NSSpectralEnergyWindow.HighDataNoAngularPicard
#print axioms ATK.NSSpectralEnergyWindow.no_angular_picard_iff_above_cap
#print axioms ATK.NSSpectralEnergyWindow.O3_iff_no_angular_picard
