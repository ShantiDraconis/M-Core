
import ATK.NSAdaptiveRestart20261230
set_option autoImplicit false
set_option maxHeartbeats 300000
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry
namespace ATK.NSSpectralEnergyWindow

/-- A reachable restart retains the actual original finite solution, its
weighted endpoint and the independent shifted-datum adaptive certificate.
Neither a global trajectory nor an angular entry is a premise. -/
def ReachableAdaptiveRestart (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3) : Prop :=
  ∃ T M : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
    ∃ hv : Sol (dadoNS ν hν S) T v,
    (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
    (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
    ∃ hM : Cota 4 M (fun ξ => v (ξ,T)),
      angularCap (4*π^2*ν) < momentPower 1 (fun ξ => v (ξ,T)) ∧
      AdaptiveRestartCertificate (shift (dadoNS ν hν S) hv.cont T M hM)

/-- Produce exactly the old residual's witness, using a genuinely later
closed angular slice and the subsequent unique extension. -/
theorem reachable_restart_produces_entry (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (_hdiv : ∀ x, div S x=0) (hr : ReachableAdaptiveRestart ν hν S) :
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap (4*π^2*ν) := by
  obtain ⟨T,M,hT,v,hv,hd,hh,hM,hAbove,hc⟩ := hr
  have hF := solF_of_sol hν hT hv hd hh
  obtain ⟨T',hT',u,hu,hud,huh,q,hq,hcap⟩ :=
    adaptive_restart_extends_entry hv hF hM hAbove hc
  have hq' : q∈Ico 0 T' := ⟨hT.le.trans hq.1.le,hq.2.trans_lt hT'⟩
  exact ⟨T',hq'.1.trans_lt hq'.2,u,hu,hud,huh,q,hq',hcap⟩

theorem O3_of_reachable_adaptive_restart (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) (hr : ReachableAdaptiveRestart ν hν S) :
    ∃ B, ∀ T', modeloNS.SmoothOn (ν,(S:E3→E3)) T' →
      ∀ t ∈ Ico 0 T', modeloNS.enstrophy (ν,(S:E3→E3)) t ≤ B := by
  obtain ⟨T,hT,v,hv,hd,hh,t,ht,hcap⟩ := reachable_restart_produces_entry ν hν S hdiv hr
  obtain ⟨q,hq,hlt⟩ := angular_closed_slice_attains_entry (solF_of_sol hν hT hv hd hh) ht hcap
  exact O3_of_angular_slice ν hν S hdiv hT hv hd hh hq hlt

/-- Exact remaining domain: the previous residual excludes every reachable
restart certified independently. No missing producer is renamed as a premise. -/
def MinimalAdaptiveRestartResidual : Prop :=
  ∀ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3), (∀ x, div S x=0) →
    ¬ PicardAngularCertificate ν hν S →
    angularCap (4*π^2*ν) < momentPower 1 (v0S S) →
    ¬ AdaptiveAngularCertificate ν hν S →
    ¬ ReachableAdaptiveRestart ν hν S →
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap (4*π^2*ν)

theorem adaptive_residual_iff_restart_residual :
    MinimalAdaptiveAngularResidual ↔ MinimalAdaptiveRestartResidual := by
  constructor
  · intro h ν hν S hdiv hp ha hc _
    exact h ν hν S hdiv hp ha hc
  · intro h ν hν S hdiv hp ha hc
    by_cases hr : ReachableAdaptiveRestart ν hν S
    · exact reachable_restart_produces_entry ν hν S hdiv hr
    · exact h ν hν S hdiv hp ha hc hr

theorem O3_iff_minimal_adaptive_restart_residual :
    EnstrophyAPrioriBoundQ modeloNS ↔ MinimalAdaptiveRestartResidual :=
  O3_iff_minimal_adaptive_residual.trans adaptive_residual_iff_restart_residual

#print axioms reachable_restart_produces_entry
#print axioms O3_of_reachable_adaptive_restart
#print axioms adaptive_residual_iff_restart_residual
#print axioms O3_iff_minimal_adaptive_restart_residual
end ATK.NSSpectralEnergyWindow

