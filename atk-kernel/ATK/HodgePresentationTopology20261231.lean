import ATK.HodgeSubmersiveAnalytic20261230
import Mathlib.Topology.Connected.LocallyPathConnected
open Algebra MvPolynomial Topology
open ATK.HodgeSubmersiveAnalytic20261230
namespace ATK.HodgePresentationTopology20261231
noncomputable section
variable {S ι σ ι' σ' : Type*} [CommRing S] [Algebra ℂ S] [Fintype ι] [Fintype σ] [Fintype ι'] [Fintype σ']
variable (P : SubmersivePresentation ℂ S ι σ) (Q : SubmersivePresentation ℂ S ι' σ')
abbrev ResidualZero := {z : ι → ℂ // presentationResidual P z = 0}
noncomputable def presentationChangeEquiv :
    ResidualZero P ≃ ResidualZero Q :=
  (presentationComplexPointsEquiv P).symm.trans (presentationComplexPointsEquiv Q)
theorem presentationChange_apply (z : ResidualZero P) (i : ι') :
    ((presentationChangeEquiv P Q z).1) i =
      eval z.1 (P.toPreSubmersivePresentation.toPresentation.toGenerators.σ (Q.val i)) := by
  let G := P.toPreSubmersivePresentation.toPresentation.toGenerators
  have hpoint : (presentationComplexPointsEquiv P).symm z = pointOfResidualZero P z.1 z.2 := by
    apply (presentationComplexPointsEquiv P).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (pointOfResidualZero_coordinates P z.1 z.2).symm
  change ((presentationComplexPointsEquiv P).symm z) (Q.val i) = _
  rw [hpoint]
  calc
    pointOfResidualZero P z.1 z.2 (Q.val i) = pointOfResidualZero P z.1 z.2 (aeval P.val (G.σ (Q.val i))) := by rw [show aeval P.val (G.σ (Q.val i)) = Q.val i from G.aeval_val_σ _]
    _ = _ := by
      unfold pointOfResidualZero
      rw [AlgHom.liftOfSurjective_apply]
      rfl
noncomputable def presentationChangeHomeomorph :
    ResidualZero P ≃ₜ ResidualZero Q where
  toEquiv := presentationChangeEquiv P Q
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun z : ResidualZero P => (presentationChangeEquiv P Q z).1 i)
    simp only [presentationChange_apply]
    exact ((ATK.HodgeProjectiveCharts20261230.contDiff_mvEval
      (P.toPreSubmersivePresentation.toPresentation.toGenerators.σ (Q.val i)) (n := 1)).continuous).comp continuous_subtype_val
  continuous_invFun := by
    change Continuous (presentationChangeEquiv Q P)
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun z : ResidualZero Q => (presentationChangeEquiv Q P z).1 i)
    simp only [presentationChange_apply]
    exact ((ATK.HodgeProjectiveCharts20261230.contDiff_mvEval
      (Q.toPreSubmersivePresentation.toPresentation.toGenerators.σ (P.val i)) (n := 1)).continuous).comp continuous_subtype_val


variable (e : S →ₐ[ℂ] ℂ)
abbrev Tangent := (presentationDerivative P (pointCoordinates P e)).ker
def zeroChartSource : Set (ResidualZero P) := Subtype.val ⁻¹' (localImplicitChart P e).source
def zeroChartTarget : Set (Tangent P e) := (fun k => ((0 : σ → ℂ), k)) ⁻¹' (localImplicitChart P e).target
theorem zeroChartSource_isOpen : IsOpen (zeroChartSource P e) :=
  (localImplicitChart P e).open_source.preimage continuous_subtype_val
theorem zeroChartTarget_isOpen : IsOpen (zeroChartTarget P e) :=
  (localImplicitChart P e).open_target.preimage (continuous_const.prodMk continuous_id)
noncomputable def zeroChartForward (z : zeroChartSource P e) : zeroChartTarget P e := by
  let ch := localImplicitChart P e
  have hz : z.1.1 ∈ ch.source := z.2
  have hzero : (ch z.1.1).1 = 0 := (localImplicitChart_fst P e z.1.1).trans z.1.2
  refine ⟨(ch z.1.1).2, ?_⟩
  change ((0 : σ → ℂ), (ch z.1.1).2) ∈ ch.target
  exact (show ((ch z.1.1).1, (ch z.1.1).2) = ((0 : σ → ℂ), (ch z.1.1).2) from Prod.ext hzero rfl) ▸ ch.map_source hz
noncomputable def zeroChartBackward (k : zeroChartTarget P e) : zeroChartSource P e := by
  let ch := localImplicitChart P e
  have hk : ((0 : σ → ℂ), k.1) ∈ ch.target := k.2
  have hzero : presentationResidual P (ch.symm ((0 : σ → ℂ), k.1)) = 0 := by
    rw [← localImplicitChart_fst P e]
    change (ch (ch.symm ((0 : σ → ℂ), k.1))).1 = 0
    rw [ch.right_inv hk]
  exact ⟨⟨ch.symm ((0 : σ → ℂ), k.1),hzero⟩,ch.map_target hk⟩
noncomputable def zeroChartHomeomorph : zeroChartSource P e ≃ₜ zeroChartTarget P e where
  toFun := zeroChartForward P e
  invFun := zeroChartBackward P e
  left_inv := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change (localImplicitChart P e).symm ((0 : σ → ℂ), ((localImplicitChart P e) z.1.1).2) = z.1.1
    have hzero : ((localImplicitChart P e) z.1.1).1 = 0 := (localImplicitChart_fst P e z.1.1).trans z.1.2
    have hh : ((0 : σ → ℂ), ((localImplicitChart P e) z.1.1).2) = (localImplicitChart P e) z.1.1 := Prod.ext hzero.symm rfl
    rw [hh]
    exact (localImplicitChart P e).left_inv z.2
  right_inv := by
    intro k
    apply Subtype.ext
    change ((localImplicitChart P e) ((localImplicitChart P e).symm ((0 : σ → ℂ), k.1))).2 = k.1
    rw [(localImplicitChart P e).right_inv k.2]
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun z : zeroChartSource P e => ((localImplicitChart P e) z.1.1).2)
    apply Continuous.snd
    apply (localImplicitChart P e).continuousOn.comp_continuous
    · exact continuous_subtype_val.comp continuous_subtype_val
    · exact fun z => z.2
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun k : zeroChartTarget P e => (localImplicitChart P e).symm ((0 : σ → ℂ), k.1))
    apply (localImplicitChart P e).symm.continuousOn.comp_continuous
    · exact continuous_const.prodMk continuous_subtype_val
    · exact fun k => k.2
theorem zeroChartSource_locallyPathConnected : LocallyPathConnectedSpace (zeroChartSource P e) := by
  letI := (zeroChartTarget_isOpen P e).locallyPathConnectedSpace
  exact (zeroChartHomeomorph P e).symm.locallyPathConnectedSpace

theorem residualZero_locallyPathConnected : LocallyPathConnectedSpace (ResidualZero P) := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x u hu hx
  let e := pointOfResidualZero P x.1 x.2
  have hxsource : x ∈ zeroChartSource P e := by
    change x.1 ∈ (localImplicitChart P e).source
    rw [← pointOfResidualZero_coordinates P x.1 x.2]
    exact localImplicitChart_mem_source P e
  let y : zeroChartSource P e := ⟨x,hxsource⟩
  letI : LocallyPathConnectedSpace (zeroChartSource P e) := zeroChartSource_locallyPathConnected P e
  have hu' : Subtype.val ⁻¹' u ∈ nhds y := (hu.preimage continuous_subtype_val).mem_nhds hx
  obtain ⟨v,⟨hvOpen,hyv,hvPath⟩,hvSub⟩ :=
    (isOpen_isPathConnected_basis y).mem_iff.mp hu'
  let w : Set (ResidualZero P) := Subtype.val '' v
  have hwOpen : IsOpen w := (zeroChartSource_isOpen P e).isOpenEmbedding_subtypeVal.isOpenMap v hvOpen
  have hxw : x ∈ w := ⟨y,hyv,rfl⟩
  have hwPath : IsPathConnected w := hvPath.image continuous_subtype_val
  have hwSub : w ⊆ u := by
    rintro z ⟨z',hz',rfl⟩
    exact hvSub hz'
  apply Filter.mem_of_superset (hwOpen.mem_nhds hxw)
  exact hwPath.subset_pathComponentIn hxw hwSub

/-- Evaluation of every ring element, not merely the chosen coordinate
generators, is continuous in the finite presentation topology. -/
theorem continuous_eval_pointOfResidualZero (s : S) :
    Continuous (fun z : ResidualZero P => pointOfResidualZero P z.1 z.2 s) := by
  let G := P.toPreSubmersivePresentation.toPresentation.toGenerators
  have hEq (z : ResidualZero P) :
      pointOfResidualZero P z.1 z.2 s = eval z.1 (G.σ s) := by
    calc
      _ = pointOfResidualZero P z.1 z.2 (aeval P.val (G.σ s)) := by
        rw [show aeval P.val (G.σ s) = s from G.aeval_val_σ s]
      _ = _ := by
        unfold pointOfResidualZero
        rw [AlgHom.liftOfSurjective_apply]
        rfl
  simp only [hEq]
  exact ((ATK.HodgeProjectiveCharts20261230.contDiff_mvEval (G.σ s) (n := 1)).continuous).comp continuous_subtype_val

open AlgebraicGeometry CategoryTheory
open ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
theorem localPresentationZero_locallyPathConnected (W : VariedadeProjetivaLisa)
    (p : projectiveAnalytification W) (L : LocalPresentationAt W p) :
    letI := L.varsFintype
    letI := L.relsFintype
    letI := (localBaseMap W L.U).toAlgebra
    LocallyPathConnectedSpace (ResidualZero L.presentation) := by
  letI := L.varsFintype
  letI := L.relsFintype
  letI := (localBaseMap W L.U).toAlgebra
  exact residualZero_locallyPathConnected L.presentation

#print axioms ResidualZero
#print axioms presentationChangeEquiv
#print axioms presentationChange_apply
#print axioms presentationChangeHomeomorph
#print axioms Tangent
#print axioms zeroChartSource
#print axioms zeroChartTarget
#print axioms zeroChartSource_isOpen
#print axioms zeroChartTarget_isOpen
#print axioms zeroChartForward
#print axioms zeroChartBackward
#print axioms zeroChartHomeomorph
#print axioms zeroChartSource_locallyPathConnected
#print axioms residualZero_locallyPathConnected
#print axioms continuous_eval_pointOfResidualZero
#print axioms localPresentationZero_locallyPathConnected
end
end ATK.HodgePresentationTopology20261231
