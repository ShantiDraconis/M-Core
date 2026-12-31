import ATK.NSEnergySafeEntry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Real Filter Topology
open ATK.LigacaoNS ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico
  ATK.NSCampos ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal
  ATK.NSContinua ATK.NSCriterio ATK.NSEnergia ATK.NSEnergySafeEntry

namespace ATK.NSEnergyWindowBudget535

/-- Exact kinetic energy identity on every attained closed subinterval:
the actual nonlinear cancellation and the already-certified energy derivative
are transported to the integrated budget without assuming regularity beyond T. -/
theorem kinetic_window_identity {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Q 0 (fun ξ => v (ξ,t)) + (2*c)*(∫ q in s..t, Q 1 (fun ξ => v (ξ,q))) =
      Q 0 (fun ξ => v (ξ,s)) := by
  have hsub : Icc s t ⊆ Icc 0 T := fun q hq => ⟨hs.trans hq.1,hq.2.trans ht⟩
  let G := fun q => (2*c)*Q 1 (fun ξ => v (ξ,q))
  let F := fun q => Q 0 (fun ξ => v (ξ,q)) + (∫ r in s..q, G r)
  have hG : ContinuousOn G (Icc s t) :=
    ((continuousOn_Q h 1).mono hsub).const_mul _
  have hDeriv (q : ℝ) (hq : q ∈ Icc s t) :
      HasDerivWithinAt (fun q => ∫ r in s..q, G r) (G q) (Icc s t) q := by
    have hi : IntervalIntegrable G volume s q := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hq.1]
      exact hG.mono (Icc_subset_Icc_right hq.2)
    letI : Fact (q ∈ Icc s t) := ⟨hq⟩
    apply intervalIntegral.integral_hasDerivWithinAt_right hi
    · exact hG.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc q
    · exact hG q hq
  have hd (q : ℝ) (hq : q ∈ Icc s t) : HasDerivWithinAt F 0 (Icc s t) q := by
    have hsum := ((energy_derivative_exact h (hsub hq)).mono hsub).add (hDeriv q hq)
    convert hsum using 1 <;> simp [G]
  have ha : AntitoneOn F (Icc s t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (f' := fun _ => 0) (fun q hq => (hd q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hd q (interior_subset hq)).mono interior_subset
    · simp
  have hm : MonotoneOn F (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (f' := fun _ => 0) (fun q hq => (hd q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hd q (interior_subset hq)).mono interior_subset
    · simp
  have he := le_antisymm (ha ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst)
    (hm ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst)
  simpa [F,G,intervalIntegral.integral_const_mul] using he

/-- Fourier enstrophy has a finite exact time-integrated budget on every
attained window, bounded by the energy at the left endpoint. -/
theorem integrated_enstrophy_le {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ q in s..t, Q 1 (fun ξ => v (ξ,q))) ≤
      Q 0 (fun ξ => v (ξ,s))/(2*c) := by
  apply (le_div_iff₀ (by positivity [h.hc] : 0<2*c)).mpr
  have he := kinetic_window_identity h hs hst ht
  nlinarith [Q_nonneg 0 (fun ξ => v (ξ,t))]

/-- Actual physical time integral retains the exact Fourier-to-physical scale. -/
theorem physical_integrated_grad_eq {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ q in s..t, ∫ x, gradSq (fatia (Ufis v) q) x) =
      (4*π^2)*(∫ q in s..t, Q 1 (fun ξ => v (ξ,q))) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le hst] at hq
  exact enstrofia_eq_Q h ⟨hs.trans hq.1,hq.2.trans ht⟩

/-- Full physical energy equality, including the precise coefficient ν. -/
theorem physical_energy_window_identity {ν T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF (4*π^2*ν) T v) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ x, ‖Ufis v (x,t)‖^2) +
      (2*ν)*(∫ q in s..t, ∫ x, gradSq (fatia (Ufis v) q) x) =
      (∫ x, ‖Ufis v (x,s)‖^2) := by
  rw [(energia_Ufis h ⟨hs.trans hst,ht⟩).2,
      (energia_Ufis h ⟨hs,hst.trans ht⟩).2,
      physical_integrated_grad_eq h hs hst ht]
  have he := kinetic_window_identity h hs hst ht
  have hQ0 (q : ℝ) : Q 0 (fun ξ => v (ξ,q)) = ∫ ξ, ‖v (ξ,q)‖^2 := by simp [Q]
  rw [hQ0 t,hQ0 s] at he
  linear_combination he

theorem physical_energy_window_budget {ν T : ℝ} {v : E3 × ℝ → C3}
    (hν : 0 < ν) (h : SolF (4*π^2*ν) T v) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ q in s..t, ∫ x, gradSq (fatia (Ufis v) q) x) ≤
      (∫ x, ‖Ufis v (x,s)‖^2)/(2*ν) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have he := physical_energy_window_identity h hs hst ht
  have hj : 0 ≤ ∫ x, ‖Ufis v (x,t)‖^2 := integral_nonneg fun _ => sq_nonneg _
  nlinarith

theorem physical_grad_budget_nonneg {ν T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF (4*π^2*ν) T v) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    0 ≤ ∫ q in s..t, ∫ x, gradSq (fatia (Ufis v) q) x := by
  rw [physical_integrated_grad_eq h hs hst ht]
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg hst
  intro q _
  exact Q_nonneg _ _

#print axioms kinetic_window_identity
#print axioms integrated_enstrophy_le
#print axioms physical_integrated_grad_eq
#print axioms physical_energy_window_identity
#print axioms physical_energy_window_budget
#print axioms physical_grad_budget_nonneg
end ATK.NSEnergyWindowBudget535
