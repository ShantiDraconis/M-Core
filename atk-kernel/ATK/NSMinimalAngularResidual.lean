import ATK.LURNI
import ATK.NSClosedAngularProducer
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Real Set Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS (E3 div modeloNS)
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos ATK.NSEquacao
open ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia
open ATK.NSEnergySafeEntry
open ATK.Conditional.NavierStokes
namespace ATK.NSSpectralEnergyWindow

/-- The old scale-small condition is subsumed by the exact angular cap. -/
theorem scaled_small_implies_angular_small (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (h : ATK.NSScaledSmallDataO3.ScaledSmallData ν S) :
    momentPower 1 (v0S S) < angularCap (4*π^2*ν) := by
  let c := 4*π^2*ν
  have hc : 0<c := by positivity
  have hh := (ATK.NSScaledSmallDataO3.scaled_iff_initial_product ν S).mp h
  let p := Q 0 (v0S S)*Q 1 (v0S S)
  have hp : 0≤p := mul_nonneg (Q_nonneg _ _) (Q_nonneg _ _)
  have hden : 0<32*π^2*(I₁+1) := by positivity [I₁_nonneg]
  have hroot : sqrt p < κLegacy c := by
    unfold κLegacy
    apply (lt_div_iff₀ hden).2
    change sqrt p * (32*π^2*(I₁+1)) < c^2
    linarith only [hh]
  have hlegacypos : 0<κLegacy c := by unfold κLegacy; positivity [I₁_nonneg]
  have hlegacy : κLegacy c < κ c := by
    rw [κ_sharp_ratio c hc]
    linarith
  obtain ⟨M,hM⟩ := cota_v0 S 4
  have hi := angular_energy_interpolation (v0S S).continuous hM
  have hX : momentPower 1 (v0S S) ≤ sqrt p := by
    exact (sq_le_sq₀ (momentPower_nonneg _ _) (Real.sqrt_nonneg p)).mp
      (by rw [Real.sq_sqrt hp];exact hi)
  exact hX.trans_lt (hroot.trans (hlegacy.trans (kappa_lt_angularCap hc)))

/-- Zero initial data are excluded by strict supercritical energy alone. -/
theorem above_angular_cap_nonzero (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (h : angularCap (4*π^2*ν) < momentPower 1 (v0S S)) :
    (S:E3→E3)≠(fun _=>0) := by
  intro hz
  have hS : S=0 := by
    apply SchwartzMap.ext
    intro x
    simpa using congrFun hz x
  subst S
  have h0 : v0S (0:SchwartzMap E3 E3)=0 := by
    unfold v0S u0c
    simp
  rw [h0] at h
  have hzero : momentPower 1 (0:SchwartzMap E3 C3)=0 := by simp [momentPower]
  rw [hzero] at h
  exact (not_lt_of_ge (angularCap_pos (show 0<4*π^2*ν by positivity)).le) h

/-- Only two genuine remaining membership restrictions: failure of the
intrinsic closed Picard certificate and strict supercritical initial
angular mass. The old nonzero, scale-small and time guards are derived. -/
def MinimalAngularResidual : Prop :=
  ∀ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3), (∀ x, div S x=0) →
    ¬ PicardAngularCertificate ν hν S →
    angularCap (4*π^2*ν) < momentPower 1 (v0S S) →
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        momentPower 1 (fun ξ => v (ξ,t)) ≤ angularCap (4*π^2*ν)

theorem minimal_angular_iff_no_angular_picard :
    MinimalAngularResidual ↔ HighDataNoAngularPicard := by
  constructor
  · intro h ν hν S hdiv _ _ hp ha
    exact h ν hν S hdiv hp ha
  · intro h ν hν S hdiv hp ha
    exact h ν hν S hdiv (above_angular_cap_nonzero ν hν S ha)
      (fun hs => (not_lt_of_ge ha.le) (scaled_small_implies_angular_small ν hν S hs))
      hp ha

theorem O3_iff_minimal_angular_residual :
    EnstrophyAPrioriBoundQ modeloNS ↔ MinimalAngularResidual :=
  O3_iff_no_angular_picard.trans minimal_angular_iff_no_angular_picard.symm

end ATK.NSSpectralEnergyWindow
#print axioms ATK.NSSpectralEnergyWindow.scaled_small_implies_angular_small
#print axioms ATK.NSSpectralEnergyWindow.above_angular_cap_nonzero
#print axioms ATK.NSSpectralEnergyWindow.MinimalAngularResidual
#print axioms ATK.NSSpectralEnergyWindow.minimal_angular_iff_no_angular_picard
#print axioms ATK.NSSpectralEnergyWindow.O3_iff_minimal_angular_residual

namespace ATK.NSSpectralEnergyWindow
open ATK.LURNI

/-- The signed coordinate retains the orientation lost by the symmetric
product. At the genuine Fourier threshold, nonpositive dominance means
exactly entry into the closed angular cap. -/
theorem angular_dominance_nonpos_iff {c : ℝ} (hc : 0<c)
    (v : E3 → C3) :
    realDominance (momentPower 1 v) (angularCap c) ≤ 0 ↔
      momentPower 1 v ≤ angularCap c :=
  real_dominance_nonpos_iff (momentPower_nonneg _ _) (angularCap_pos hc)

theorem angular_dominance_pos_iff {c : ℝ} (hc : 0<c)
    (v : E3 → C3) :
    0 < realDominance (momentPower 1 v) (angularCap c) ↔
      angularCap c < momentPower 1 v :=
  real_dominance_pos_iff (momentPower_nonneg _ _) (angularCap_pos hc)

/-- Actual residual, expressed in the bounded oriented coordinate:
the same two intrinsic guards and the same genuine solution. -/
def OrientedAngularResidual : Prop :=
  ∀ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3), (∀ x, div S x=0) →
    ¬ PicardAngularCertificate ν hν S →
    0 < realDominance (momentPower 1 (v0S S)) (angularCap (4*π^2*ν)) →
    ∃ T : ℝ, 0<T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p)=0) ∧
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) ∧
      ∃ t : ℝ, t ∈ Ico 0 T ∧
        realDominance (momentPower 1 (fun ξ => v (ξ,t))) (angularCap (4*π^2*ν)) ≤ 0

theorem oriented_angular_iff_minimal :
    OrientedAngularResidual ↔ MinimalAngularResidual := by
  constructor
  · intro h ν hν S hdiv hp ha
    have hc : 0 < 4*π^2*ν := by positivity
    obtain ⟨T,hT,v,hv,hip,hcj,t,ht,hd⟩ :=
      h ν hν S hdiv hp ((angular_dominance_pos_iff hc _).mpr ha)
    exact ⟨T,hT,v,hv,hip,hcj,t,ht,(angular_dominance_nonpos_iff hc _).mp hd⟩
  · intro h ν hν S hdiv hp ha
    have hc : 0 < 4*π^2*ν := by positivity
    obtain ⟨T,hT,v,hv,hip,hcj,t,ht,hd⟩ :=
      h ν hν S hdiv hp ((angular_dominance_pos_iff hc _).mp ha)
    exact ⟨T,hT,v,hv,hip,hcj,t,ht,(angular_dominance_nonpos_iff hc _).mpr hd⟩

theorem O3_iff_oriented_angular_residual :
    EnstrophyAPrioriBoundQ modeloNS ↔ OrientedAngularResidual :=
  O3_iff_minimal_angular_residual.trans oriented_angular_iff_minimal.symm

#print axioms angular_dominance_nonpos_iff
#print axioms angular_dominance_pos_iff
#print axioms oriented_angular_iff_minimal
#print axioms O3_iff_oriented_angular_residual
end ATK.NSSpectralEnergyWindow
