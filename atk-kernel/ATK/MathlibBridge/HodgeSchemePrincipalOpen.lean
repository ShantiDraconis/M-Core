import ATK.MathlibBridge.HodgeSchemePoints

/-! Compatibility between the scheme morphism of an affine localization and
the principal-open homeomorphism on complex points. -/
namespace ATK.MathlibBridge.HodgeSchemePoints

open CategoryTheory Opposite AlgebraicGeometry
open HodgePrincipalOpen
attribute [local instance] characterTopology pointTopology

variable {A S : Type} [CommRing A] [CommRing S]
  [Algebra ℂ A] [Algebra ℂ S] [Algebra A S] [IsScalarTower ℂ A S]
  (g : A) [IsLocalization.Away g S]

/-- The actual morphism of affine schemes over Spec ℂ induced by localization. -/
noncomputable def localizationMap :
    affine (CommAlgCat.of ℂ S) ⟶ affine (CommAlgCat.of ℂ A) :=
  (algSpec (CommRingCat.of ℂ)).map (CommAlgCat.ofHom (Algebra.algHom ℂ A S)).op

/-- On points, the scheme morphism induced by an algebra map is restriction. -/
theorem affinePointEquiv_comp {B C : Type} [CommRing B] [CommRing C]
    [Algebra ℂ B] [Algebra ℂ C] (u : B →ₐ[ℂ] C) (f : C →ₐ[ℂ] ℂ) :
    affinePointEquiv (CommAlgCat.of ℂ C) f ≫
        (algSpec (CommRingCat.of ℂ)).map (CommAlgCat.ofHom u).op =
      affinePointEquiv (CommAlgCat.of ℂ B) (f.comp u) := by
  let F := algSpec (CommRingCat.of ℂ)
  change F.map (CommAlgCat.ofHom f).op ≫ F.map (CommAlgCat.ofHom u).op =
    F.map ((CommAlgCat.ofHom f).op ≫ (CommAlgCat.ofHom u).op)
  exact (F.map_comp _ _).symm

/-- Under the scheme-to-character identification, localized scheme points
are exactly the nonvanishing character locus, with its subspace topology. -/
noncomputable def localizedSchemePoints :
    ComplexPoints (affine (CommAlgCat.of ℂ S)) ≃ₜ
      {h : A →ₐ[ℂ] ℂ // h g ≠ 0} :=
  (affinePointHomeomorph (CommAlgCat.of ℂ S)).symm.trans (pointHomeomorph g)

theorem localizationMap_onPoints (x : ComplexPoints (affine (CommAlgCat.of ℂ S))) :
    x ≫ localizationMap (A := A) (S := S) =
      affinePointEquiv (CommAlgCat.of ℂ A) ((localizedSchemePoints g x).val) := by
  let f := (affinePointEquiv (CommAlgCat.of ℂ S)).symm x
  have hx : affinePointEquiv (CommAlgCat.of ℂ S) f = x :=
    Equiv.apply_symm_apply _ x
  calc
    x ≫ localizationMap (A := A) (S := S) =
        affinePointEquiv (CommAlgCat.of ℂ S) f ≫ localizationMap (A := A) (S := S) :=
      congrArg (fun y => y ≫ localizationMap (A := A) (S := S)) hx.symm
    _ = affinePointEquiv (CommAlgCat.of ℂ A) (f.comp (Algebra.algHom ℂ A S)) :=
      affinePointEquiv_comp _ _
    _ = _ := rfl

include g in
/-- The actual point map is an open embedding whose image is the principal open. -/
theorem localization_isOpenEmbedding :
    Topology.IsOpenEmbedding
      (fun x : ComplexPoints (affine (CommAlgCat.of ℂ S)) =>
        x ≫ localizationMap (A := A) (S := S)) := by
  have hsub : Topology.IsOpenEmbedding
      (Subtype.val : {h : A →ₐ[ℂ] ℂ // h g ≠ 0} → (A →ₐ[ℂ] ℂ)) :=
    (isOpen_nonvanishing g).isOpenEmbedding_subtypeVal
  have h := (affinePointHomeomorph (CommAlgCat.of ℂ A)).isOpenEmbedding.comp
    (hsub.comp (localizedSchemePoints (S := S) g).isOpenEmbedding)
  convert h using 1
  funext x
  exact localizationMap_onPoints g x

end ATK.MathlibBridge.HodgeSchemePoints

#print axioms ATK.MathlibBridge.HodgeSchemePoints.affinePointEquiv_comp
#print axioms ATK.MathlibBridge.HodgeSchemePoints.localizedSchemePoints
#print axioms ATK.MathlibBridge.HodgeSchemePoints.localizationMap_onPoints
#print axioms ATK.MathlibBridge.HodgeSchemePoints.localization_isOpenEmbedding
