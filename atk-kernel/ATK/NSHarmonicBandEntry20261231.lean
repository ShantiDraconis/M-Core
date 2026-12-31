
import ATK.NSHarmonicBandProducer20261231
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry
namespace ATK.NSSpectralEnergyWindow

/-- For strictly positive band masses, the new certified coefficient is
at least twice the previous coefficient. -/
theorem harmonic_band_ge_twice_old {mL mH gap : ℝ}
    (hL : 0 < mL) (hH : 0 < mH) :
    2*((gap/2)^2*min mL mH) ≤ gap^2*mL*mH/(mL+mH) := by
  have hpos : 0 < mL+mH := add_pos hL hH
  apply (le_div_iff₀ hpos).2
  rcases le_total mL mH with h | h
  · rw [min_eq_left h]
    calc
      2*((gap/2)^2*mL)*(mL+mH) = (gap^2*mL)*((mL+mH)/2) := by ring
      _ ≤ (gap^2*mL)*mH := mul_le_mul_of_nonneg_left (by linarith only [h]) (mul_nonneg (sq_nonneg gap) hL.le)
      _ = gap^2*mL*mH := rfl
  · rw [min_eq_right h]
    calc
      2*((gap/2)^2*mH)*(mL+mH) = (gap^2*mH)*((mL+mH)/2) := by ring
      _ ≤ (gap^2*mH)*mL := mul_le_mul_of_nonneg_left (by linarith only [h]) (mul_nonneg (sq_nonneg gap) hH.le)
      _ = gap^2*mL*mH := by ring

#print axioms harmonic_band_ge_twice_old
/-- The finite attained-entry witness of W03 itself, not just a global conclusion. -/
theorem attained_entry_of_uniform_harmonic_band_spread (ν : ℝ) (hν : 0<ν)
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
    ∃ t ∈ Ico 0 T,
      momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap (4*π^2*ν) := by
  by_contra! hn
  have hcap : momentPower 1 (fun ξ => v (ξ,τ)) ≤ angularCap (4*π^2*ν) := by
    refine attained_entry_of_uniform_spectral_budget ν hν S hdiv hT hv hd hh
      hτ hη hηc (by positivity [angularCap_pos (show 0<4*π^2*ν by positivity)]) ?_ ?_ hbudget
    · intro q hq
      have ht : q∈Ico 0 T := ⟨hq.1,hq.2.trans_lt hτ.2⟩
      have h := solF_of_sol hν hT hv hd hh
      obtain ⟨C3,h3⟩ := h.pesos 3
      obtain ⟨C4,h4⟩ := h.pesos 4
      obtain ⟨C5,h5⟩ := h.pesos 5
      have hX := (angularCap_pos (show 0<4*π^2*ν by positivity)).trans (hn q ht)
      have hvar := critical_interpolation_harmonic_bands (h.cont_slice (Ico_subset_Icc_self ht))
        (h3 q (Ico_subset_Icc_self ht)) (h4 q (Ico_subset_Icc_self ht)) (h5 q (Ico_subset_Icc_self ht))
        hX hlr hL hH hLl hHr
      have hs := hspread q hq
      dsimp only at hs
      have hp := mul_le_mul_of_nonneg_left hvar (show 0≤2*π^5 by positivity)
      linarith only [hs,hp]
    · intro q hq
      have hqT : q∈Ico 0 T := ⟨hq.1,hq.2.trans_lt hτ.2⟩
      exact lower_third_moment_above_angular_cap ν hν S hdiv hT hv hd hh hA0 hqT (hn q hqT)
  exact (not_le_of_gt (hn τ hτ)) hcap

#print axioms attained_entry_of_uniform_harmonic_band_spread

end ATK.NSSpectralEnergyWindow
