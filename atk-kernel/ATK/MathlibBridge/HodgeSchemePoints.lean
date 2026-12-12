import ATK.MathlibBridge.HodgePrincipalOpenTopology
import Mathlib.AlgebraicGeometry.Group.Affine

/-! Complex points of schemes over Spec ℂ with the final topology for affine
parameterizations. Agreement with the affine evaluation topology is proved. -/
namespace ATK.MathlibBridge.HodgeSchemePoints

open CategoryTheory Opposite AlgebraicGeometry
open scoped Topology
open HodgePrincipalOpen

abbrev ComplexScheme := Over (Spec (CommRingCat.of ℂ))

noncomputable abbrev affine (A : CommAlgCat.{0} ℂ) : ComplexScheme :=
  (algSpec (CommRingCat.of ℂ)).obj (op A)

noncomputable abbrev point := affine (CommAlgCat.of ℂ ℂ)

abbrev ComplexPoints (X : ComplexScheme) := point ⟶ X

noncomputable def affinePointEquiv (A : CommAlgCat.{0} ℂ) :
    (A →ₐ[ℂ] ℂ) ≃ ComplexPoints (affine A) where
  toFun f := (algSpec (CommRingCat.of ℂ)).map (CommAlgCat.ofHom f).op
  invFun f := ((algSpec.fullyFaithful (R := CommRingCat.of ℂ)).preimage f).unop.hom
  left_inv f := by
    change (((algSpec.fullyFaithful (R := CommRingCat.of ℂ)).preimage
      ((algSpec (CommRingCat.of ℂ)).map (CommAlgCat.ofHom f).op)).unop.hom) = f
    rw [Functor.FullyFaithful.preimage_map]
    rfl
  right_inv f := by
    change (algSpec (CommRingCat.of ℂ)).map
      ((algSpec.fullyFaithful (R := CommRingCat.of ℂ)).preimage f) = f
    exact Functor.FullyFaithful.map_preimage _ _

structure AffineParameterization (X : ComplexScheme) where
  ring : CommAlgCat.{0} ℂ
  into : affine ring ⟶ X

noncomputable def paramMap {X : ComplexScheme} (p : AffineParameterization X)
    (f : p.ring →ₐ[ℂ] ℂ) : ComplexPoints X :=
  affinePointEquiv p.ring f ≫ p.into

/-- Final topology from all affine parameterizations. -/
noncomputable abbrev pointTopology (X : ComplexScheme) :
    TopologicalSpace (ComplexPoints X) :=
  ⨆ p : AffineParameterization X, TopologicalSpace.coinduced (paramMap p)
    (characterTopology p.ring)

theorem continuous_paramMap {X : ComplexScheme} (p : AffineParameterization X) :
    Continuous[characterTopology p.ring, pointTopology X] (paramMap p) :=
  continuous_iff_coinduced_le.mpr (le_iSup (fun q : AffineParameterization X =>
    TopologicalSpace.coinduced (paramMap q) (characterTopology q.ring)) p)

theorem continuous_iff_affine {X : ComplexScheme} {Z : Type*} [t : TopologicalSpace Z]
    (f : ComplexPoints X → Z) :
    Continuous[pointTopology X, t] f ↔
      ∀ p : AffineParameterization X, Continuous[characterTopology p.ring, t] (f ∘ paramMap p) := by
  unfold pointTopology
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ => continuous_coinduced_dom

/-- Scheme morphisms give continuous maps on complex points. -/
theorem continuous_postcomp {X Y : ComplexScheme} (u : X ⟶ Y) :
    Continuous[pointTopology X, pointTopology Y] (fun f : ComplexPoints X => f ≫ u) := by
  apply (continuous_iff_affine (t := pointTopology Y) _).mpr
  intro p
  change Continuous[characterTopology p.ring, pointTopology Y]
    (fun f => (affinePointEquiv p.ring f ≫ p.into) ≫ u)
  simp only [Category.assoc]
  exact continuous_paramMap (X := Y) ⟨p.ring, p.into ≫ u⟩

private theorem affinePointEquiv_symm_paramMap (A : CommAlgCat.{0} ℂ)
    (p : AffineParameterization (affine A)) (f : p.ring →ₐ[ℂ] ℂ) :
    (affinePointEquiv A).symm (paramMap p f) =
      f.comp ((algSpec.fullyFaithful (R := CommRingCat.of ℂ)).preimage p.into).unop.hom := by
  apply (affinePointEquiv A).injective
  rw [Equiv.apply_symm_apply]
  let F := algSpec (CommRingCat.of ℂ)
  let k := (algSpec.fullyFaithful (R := CommRingCat.of ℂ)).preimage p.into
  change F.map (CommAlgCat.ofHom f).op ≫ p.into =
    F.map ((CommAlgCat.ofHom f).op ≫ k)
  rw [F.map_comp, Functor.FullyFaithful.map_preimage]

section Affine
attribute [local instance] characterTopology pointTopology

/-- On affine schemes, the final topology is exactly the evaluation topology. -/
noncomputable def affinePointHomeomorph (A : CommAlgCat.{0} ℂ) :
    (A →ₐ[ℂ] ℂ) ≃ₜ ComplexPoints (affine A) where
  toEquiv := affinePointEquiv A
  continuous_toFun := by
    have h := continuous_paramMap (X := affine A) ⟨A, 𝟙 _⟩
    change Continuous (fun f : A →ₐ[ℂ] ℂ => affinePointEquiv A f ≫ 𝟙 (affine A)) at h
    change Continuous (fun f : A →ₐ[ℂ] ℂ => affinePointEquiv A f)
    simpa only [Category.comp_id] using h
  continuous_invFun := by
    apply (continuous_iff_affine _).mpr
    intro p
    apply (continuous_iff_eval _).mpr
    intro a
    have h := continuous_eval
      (((algSpec.fullyFaithful (R := CommRingCat.of ℂ)).preimage p.into).unop.hom a)
    change Continuous (fun z => ((affinePointEquiv A).symm (paramMap p z)) a)
    simpa only [affinePointEquiv_symm_paramMap, AlgHom.comp_apply] using h

end Affine

attribute [local instance] pointTopology in
/-- The global complex-point construction valued in topological spaces. -/
noncomputable def complexPointsFunctor : ComplexScheme ⥤ TopCat.{0} where
  obj X := @TopCat.of (ComplexPoints X) (pointTopology X)
  map u := TopCat.ofHom ⟨fun f => f ≫ u, continuous_postcomp u⟩
  map_id X := by
    apply ConcreteCategory.ext
    apply ContinuousMap.ext
    intro f
    exact Category.comp_id f
  map_comp u v := by
    apply ConcreteCategory.ext
    apply ContinuousMap.ext
    intro f
    exact (Category.assoc f u v).symm

end ATK.MathlibBridge.HodgeSchemePoints

#print axioms ATK.MathlibBridge.HodgeSchemePoints.affinePointEquiv
#print axioms ATK.MathlibBridge.HodgeSchemePoints.continuous_postcomp
#print axioms ATK.MathlibBridge.HodgeSchemePoints.affinePointHomeomorph
#print axioms ATK.MathlibBridge.HodgeSchemePoints.complexPointsFunctor
