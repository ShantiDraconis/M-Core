import ATK.HodgeAffinePointTransport20261231
import Mathlib.RingTheory.Localization.Away.Basic

open Algebra MvPolynomial Topology
open ATK.HodgeSubmersiveAnalytic20261230 ATK.HodgePresentationTopology20261231
namespace ATK.HodgeAffineEvaluationTopology20261231

structure ComplexPoint (S : Type*) [CommRing S] [Algebra ℂ S] where
  hom : S →ₐ[ℂ] ℂ

variable {S : Type*} [CommRing S] [Algebra ℂ S]

noncomputable instance : TopologicalSpace (ComplexPoint S) :=
  TopologicalSpace.induced (fun x : ComplexPoint S => (x.hom : S → ℂ)) inferInstance

theorem continuous_allEvaluations :
    Continuous (fun x : ComplexPoint S => (x.hom : S → ℂ)) :=
  continuous_induced_dom

theorem continuous_evaluation (s : S) :
    Continuous (fun x : ComplexPoint S => x.hom s) :=
  (continuous_apply s).comp continuous_allEvaluations

theorem continuous_complexPoint_iff {T : Type*} [TopologicalSpace T] (f : T → ComplexPoint S) :
    Continuous f ↔ ∀ s : S, Continuous (fun x => (f x).hom s) := by
  rw [continuous_induced_rng]
  exact continuous_pi_iff

variable {ι σ : Type*} [Fintype ι] [Fintype σ]
variable (P : SubmersivePresentation ℂ S ι σ)
noncomputable def canonicalPointHomeomorph : ComplexPoint S ≃ₜ ResidualZero P where
  toFun x := ⟨pointCoordinates P x.hom,presentationResidual_zero P x.hom⟩
  invFun z := ⟨pointOfResidualZero P z.1 z.2⟩
  left_inv := by
    intro x
    cases x with
    | mk h =>
      apply congrArg ComplexPoint.mk
      apply pointCoordinates_injective P
      exact pointOfResidualZero_coordinates P (pointCoordinates P h) (presentationResidual_zero P h)
  right_inv z := Subtype.ext (pointOfResidualZero_coordinates P z.1 z.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_evaluation (P.val i)
  continuous_invFun := by
    rw [continuous_complexPoint_iff]
    intro s
    exact continuous_eval_pointOfResidualZero P s

include P in
theorem canonicalPoint_locallyPathConnected :
    LocallyPathConnectedSpace (ComplexPoint S) := by
  letI := residualZero_locallyPathConnected P
  exact (canonicalPointHomeomorph P).symm.locallyPathConnectedSpace

section BasicOpen
variable {R T : Type*} [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T] [Algebra R T] [IsScalarTower ℂ R T]
variable (f : R) [IsLocalization.Away f T]

def basicOpenPoints : Set (ComplexPoint R) := {x | x.hom f ≠ 0}
theorem basicOpenPoints_isOpen : IsOpen (basicOpenPoints f) :=
  isOpen_ne_fun (continuous_evaluation f) continuous_const

def localizationRestriction (x : ComplexPoint T) : basicOpenPoints f := by
  refine ⟨⟨x.hom.comp (IsScalarTower.toAlgHom ℂ R T)⟩,?_⟩
  change x.hom (algebraMap R T f) ≠ 0
  exact (IsUnit.map x.hom (IsLocalization.Away.algebraMap_isUnit f)).ne_zero

noncomputable def localizationExtension (x : basicOpenPoints f) : ComplexPoint T :=
  ⟨IsLocalization.Away.liftAlgHom f (isUnit_iff_ne_zero.mpr x.2)⟩

theorem localizationRestriction_extension (x : basicOpenPoints f) :
    localizationRestriction f (localizationExtension (T := T) f x) = x := by
  apply Subtype.ext
  apply congrArg ComplexPoint.mk
  apply AlgHom.ext
  intro r
  change IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr x.2) (algebraMap R T r) = x.1.hom r
  exact IsLocalization.Away.lift_eq f (isUnit_iff_ne_zero.mpr x.2) r

theorem localizationExtension_restriction (x : ComplexPoint T) :
    localizationExtension (T := T) f (localizationRestriction f x) = x := by
  apply congrArg ComplexPoint.mk
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  apply RingHom.ext
  intro r
  change IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr (localizationRestriction f x).2) (algebraMap R T r) = x.hom (algebraMap R T r)
  exact IsLocalization.Away.lift_eq f (isUnit_iff_ne_zero.mpr (localizationRestriction f x).2) r

theorem localizationExtension_eval (x : basicOpenPoints f) (s : T)
    (n : ℕ) (r : R) (hs : s * algebraMap R T f ^ n = algebraMap R T r) :
    (localizationExtension (T := T) f x).hom s = x.1.hom r / x.1.hom f ^ n := by
  have hne : x.1.hom f ^ n ≠ 0 := pow_ne_zero n x.2
  apply (eq_div_iff hne).mpr
  have hh := congrArg (localizationExtension (T := T) f x).hom hs
  rw [map_mul, map_pow] at hh
  change (localizationExtension (T := T) f x).hom s *
    (localizationExtension (T := T) f x).hom (algebraMap R T f) ^ n =
    (localizationExtension (T := T) f x).hom (algebraMap R T r) at hh
  have hEval (a : R) : (localizationExtension (T := T) f x).hom (algebraMap R T a) = x.1.hom a := by
    change IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr x.2) (algebraMap R T a) = _
    rw [IsLocalization.Away.lift_eq]
    rfl
  rw [hEval f, hEval r] at hh
  exact hh

noncomputable def localizationBasicOpenHomeomorph : ComplexPoint T ≃ₜ basicOpenPoints f where
  toFun := localizationRestriction f
  invFun := localizationExtension f
  left_inv := localizationExtension_restriction f
  right_inv := localizationRestriction_extension f
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_complexPoint_iff]
    intro r
    exact continuous_evaluation (algebraMap R T r)
  continuous_invFun := by
    rw [continuous_complexPoint_iff]
    intro s
    obtain ⟨n,r,hs⟩ := IsLocalization.Away.surj f s
    simp only [localizationExtension_eval f _ s n r hs]
    exact ((continuous_evaluation r).comp continuous_subtype_val).div
      (((continuous_evaluation f).comp continuous_subtype_val).pow n) (fun x => pow_ne_zero n x.2)
end BasicOpen
section SchemeBasicOpen
open AlgebraicGeometry CategoryTheory
open ATK.HodgeOficial

theorem localBaseMap_restrict (W : VariedadeProjetivaLisa) (U V : W.X.Opens) (h : V ≤ U) :
    (W.X.presheaf.map (homOfLE h).op).hom.comp (localBaseMap W U) = localBaseMap W V := by
  unfold localBaseMap
  change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ W.estrutura.appLE ⊤ U (localBaseLE W U) ≫
    W.X.presheaf.map (homOfLE h).op).hom = _
  rw [Scheme.Hom.appLE_map]

noncomputable def schemeBasicOpenHomeomorph (W : VariedadeProjetivaLisa)
    (U : W.X.Opens) (hU : IsAffineOpen U) (f : Γ(W.X,U)) :
    letI := (localBaseMap W U).toAlgebra
    letI := (localBaseMap W (W.X.basicOpen f)).toAlgebra
    ComplexPoint Γ(W.X,W.X.basicOpen f) ≃ₜ basicOpenPoints f := by
  letI := (localBaseMap W U).toAlgebra
  letI := (localBaseMap W (W.X.basicOpen f)).toAlgebra
  letI : IsLocalization.Away f Γ(W.X,W.X.basicOpen f) := hU.isLocalization_basicOpen f
  letI : IsScalarTower ℂ Γ(W.X,U) Γ(W.X,W.X.basicOpen f) :=
    IsScalarTower.of_algebraMap_eq' (localBaseMap_restrict W U _ (W.X.basicOpen_le f)).symm
  exact localizationBasicOpenHomeomorph f

end SchemeBasicOpen
#print axioms ComplexPoint
#print axioms continuous_allEvaluations
#print axioms continuous_evaluation
#print axioms continuous_complexPoint_iff
#print axioms canonicalPointHomeomorph
#print axioms canonicalPoint_locallyPathConnected
#print axioms basicOpenPoints
#print axioms basicOpenPoints_isOpen
#print axioms localizationRestriction
#print axioms localizationExtension
#print axioms localizationRestriction_extension
#print axioms localizationExtension_restriction
#print axioms localizationExtension_eval
#print axioms localizationBasicOpenHomeomorph
#print axioms localBaseMap_restrict
#print axioms schemeBasicOpenHomeomorph
end ATK.HodgeAffineEvaluationTopology20261231
