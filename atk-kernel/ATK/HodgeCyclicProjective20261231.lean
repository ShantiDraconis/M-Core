import ATK.HodgeCyclicCoverConnected20261231
import ATK.HodgeProjectiveRay20261230
import Mathlib.Topology.Connected.LocallyPathConnected

open MvPolynomial Topology AlgebraicGeometry CategoryTheory
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
open ATK.HodgeLinearProjective20261230 ATK.HodgeCyclicCoverConnected20261231
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ATK.HodgeCyclicProjective20261231
noncomputable section

variable {N : ℕ} {I : Type} [Fintype I] [Nonempty I]
variable (e : Fin (N+1) ≃ Option I)
variable (d : ℕ) (F : MvPolynomial I ℂ)

def ix := e.symm none

def iz (j : I) := e.symm (some j)

def cyclicPolynomial : MvPolynomial (Fin (N+1)) ℂ :=
  X (ix e) ^ d - rename (iz e) F

theorem cyclicPolynomial_homogeneous (hF : F.IsHomogeneous d) :
    (cyclicPolynomial e d F).IsHomogeneous d := by
  unfold cyclicPolynomial
  exact (isHomogeneous_X_pow _ _).sub hF.rename_isHomogeneous

def cyclicIdeal : Ideal (MvPolynomial (Fin (N+1)) ℂ) :=
  Ideal.span {cyclicPolynomial e d F}

theorem cyclicIdeal_homogeneous (hF : F.IsHomogeneous d) :
    (cyclicIdeal e d F).IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ) := by
  unfold cyclicIdeal
  apply Ideal.homogeneous_span
  intro p hp
  rw [Set.mem_singleton_iff.mp hp]
  exact ⟨d,cyclicPolynomial_homogeneous e d F hF⟩

def vec (x : ℂ) (z : I → ℂ) : V N :=
  fun i => (e i).elim x z

@[simp] theorem vec_x (x : ℂ) (z : I → ℂ) :
    vec e x z (ix e) = x := by simp [vec,ix]

@[simp] theorem vec_z (x : ℂ) (z : I → ℂ) (j : I) :
    vec e x z (iz e j) = z j := by simp [vec,iz]

theorem vec_eta (v : V N) : vec e (v (ix e)) (fun j => v (iz e j)) = v := by
  funext i
  unfold vec ix iz
  cases h : e i with
  | none => simpa [h] using congrArg v (e.symm_apply_apply i)
  | some j => simpa [h] using congrArg v (e.symm_apply_apply i)

theorem vec_ne_zero (x : ℂ) {z : I → ℂ} (hz : z ≠ 0) :
    vec e x z ≠ 0 := by
  intro h
  exact hz (funext (fun j => by simpa using congrFun h (iz e j)))

theorem continuous_vec {A : Type*} [TopologicalSpace A]
    {x : A → ℂ} {z : A → I → ℂ}
    (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun a => vec e (x a) (z a)) := by
  apply continuous_pi
  intro i
  cases h : e i with
  | none => simpa [vec,h] using hx
  | some j => simpa [vec,h,Function.comp_def] using (continuous_apply j).comp hz

theorem eval_cyclicPolynomial (v : V N) :
    eval v (cyclicPolynomial e d F) =
      v (ix e)^d - eval (fun j => v (iz e j)) F := by
  simp [cyclicPolynomial,eval_rename,Function.comp_def]

include e in
theorem eval_zero_homogeneous (hd : 0 < d) (hF : F.IsHomogeneous d) :
    eval (0 : I → ℂ) F = 0 := by
  have hh := eval_smul_homog (hF.rename_isHomogeneous (f := iz e)) 0 (0 : V N)
  rw [zero_smul,zero_pow (Nat.ne_of_gt hd),zero_mul,eval_rename] at hh
  exact hh

theorem mk_mem_cyclic_iff (hF : F.IsHomogeneous d) (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Zeros (cyclicIdeal e d F) ↔
      v (ix e)^d = eval (fun j => v (iz e j)) F := by
  rw [mem_zeros_mk]
  constructor
  · intro h
    have hh := h _ (Ideal.subset_span (Set.mem_singleton _)) d
      (cyclicPolynomial_homogeneous e d F hF)
    rw [eval_cyclicPolynomial,sub_eq_zero] at hh
    exact hh
  · intro h
    have hk : cyclicIdeal e d F ≤ RingHom.ker (eval v) := by
      rw [cyclicIdeal,Ideal.span_le]
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      change cyclicPolynomial e d F ∈ RingHom.ker (eval v)
      rw [RingHom.mem_ker,eval_cyclicPolynomial,sub_eq_zero]
      exact h
    intro f hf _ _
    exact RingHom.mem_ker.mp (hk hf)

/-- For every positive degree homogeneous branch polynomial with a genuine
nonzero branch point, the projective cyclic zero locus is connected.
This includes all degrees, arbitrary homogeneous polynomials in the
remaining coordinates, and the full zero fiber. -/
theorem connected_cyclicProjective (hd : 0 < d) (hF : F.IsHomogeneous d)
    (z₀ : I → ℂ) (hz₀ : z₀ ≠ 0) (hzero : eval z₀ F = 0) :
    ConnectedSpace (Zeros (cyclicIdeal e d F)) := by
  let X := {z : I → ℂ // z ≠ 0}
  letI : PathConnectedSpace X := punctured_complex_pathConnected
  let f : X → ℂ := fun z => eval z.1 F
  have hf : Continuous f := (MvPolynomial.continuous_eval F).comp continuous_subtype_val
  letI : ConnectedSpace (CyclicCover d f) := connected_cyclicCover d hd f hf ⟨z₀,hz₀⟩ hzero
  let g : CyclicCover d f → Zeros (cyclicIdeal e d F) := fun p =>
    ⟨Projectivization.mk ℂ (vec e p.1.1 p.1.2.1) (vec_ne_zero e _ p.1.2.2),
      (mk_mem_cyclic_iff e d F hF _ _).mpr (by simpa using p.2)⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply (continuous_mk' N).comp
    apply Continuous.subtype_mk
    exact continuous_vec e (continuous_fst.comp continuous_subtype_val)
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hs : Function.Surjective g := by
    intro p
    let v := p.1.rep
    have hv : v ≠ 0 := p.1.rep_nonzero
    have hp : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
    have heq := (mk_mem_cyclic_iff e d F hF v hv).mp (hp.symm ▸ p.2)
    let z : I → ℂ := fun j => v (iz e j)
    have hz : z ≠ 0 := by
      intro h
      have hx : v (ix e) = 0 := by
        apply eq_zero_of_pow_eq_zero (n := d)
        change v (ix e)^d = 0
        change v (ix e)^d = eval z F at heq
        rw [heq,h,eval_zero_homogeneous e d F hd hF]
      apply hv
      change v = 0
      rw [← vec_eta e v,hx]
      change vec e 0 z = 0
      rw [h]
      funext i
      unfold vec
      cases e i <;> rfl
    refine ⟨⟨(v (ix e),⟨z,hz⟩),heq⟩,Subtype.ext ?_⟩
    change Projectivization.mk ℂ (vec e (v (ix e)) z) _ = p.1
    simp only [show vec e (v (ix e)) z = v from vec_eta e v]
    exact hp
  exact hs.connectedSpace hg

/-- The producer transports to the actual embedded analytification, not to
an unrelated model whose connectivity was imposed. The hypothesis is the
geometric equation of the actual closed image in projective space. -/
theorem embedded_cyclic_connected (hd : 0 < d) (hF : F.IsHomogeneous d)
    (z₀ : I → ℂ) (hz₀ : z₀ ≠ 0) (hzero : eval z₀ F = 0)
    (W : VariedadeProjetivaLisa) (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i]
    (h : Set.range i = ProjectiveSpectrum.zeroLocus
      (homogeneousSubmodule (Fin (N+1)) ℂ) (cyclicIdeal e d F)) :
    ConnectedSpace (Zeros (embeddingIdeal W N i).toIdeal) := by
  change Set.range (fun x : W.X => (show ProjectiveSpectrum
      (homogeneousSubmodule (Fin (N+1)) ℂ) from i x)) = _ at h
  have heq : Zeros (embeddingIdeal W N i).toIdeal = Zeros (cyclicIdeal e d F) :=
    (embeddedRay_preimage W N i).symm.trans
      ((congrArg (Set.preimage (analyticToSpectrum (N := N))) h).trans
        (analyticToSpectrum_zeroLocus _ (cyclicIdeal_homogeneous e d F hF)))
  rw [heq]
  exact connected_cyclicProjective e d F hd hF z₀ hz₀ hzero

/-- Once the local smooth chart theorem has been identified with the same
classical topology, the global path-connectedness is no longer an
independent obligation. -/
theorem pathConnected_cyclicProjective_of_local
    (hd : 0 < d) (hF : F.IsHomogeneous d)
    (z₀ : I → ℂ) (hz₀ : z₀ ≠ 0) (hzero : eval z₀ F = 0)
    [LocallyPathConnectedSpace (Zeros (cyclicIdeal e d F))] :
    PathConnectedSpace (Zeros (cyclicIdeal e d F)) := by
  letI := connected_cyclicProjective e d F hd hF z₀ hz₀ hzero
  exact PathConnectedSpace.of_locallyPathConnectedSpace

#print axioms cyclicPolynomial_homogeneous
#print axioms cyclicIdeal_homogeneous
#print axioms eval_zero_homogeneous
#print axioms mk_mem_cyclic_iff
#print axioms connected_cyclicProjective
#print axioms embedded_cyclic_connected
#print axioms pathConnected_cyclicProjective_of_local
end
end ATK.HodgeCyclicProjective20261231
