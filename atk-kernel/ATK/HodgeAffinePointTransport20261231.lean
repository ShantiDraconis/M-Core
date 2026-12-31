import ATK.HodgePresentationTopology20261231
open AlgebraicGeometry CategoryTheory Topology
open ATK.HodgeOficial ATK.HodgeProjectiveRay20261230 ATK.HodgeSubmersiveAnalytic20261230
namespace ATK.HodgeAffinePointTransport20261231

noncomputable section

variable (W : VariedadeProjetivaLisa) (U : W.X.Opens) (hU : IsAffineOpen U)

theorem localBaseMap_spec :
    Spec.map (CommRingCat.ofHom (localBaseMap W U)) = hU.fromSpec ≫ W.estrutura := by
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      W.estrutura.appLE ⊤ U (localBaseLE W U)) = _
  rw [Spec.map_comp]
  have htop : (isAffineOpen_top (Spec (CommRingCat.of ℂ))).fromSpec =
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  rw [← htop]
  exact IsAffineOpen.SpecMap_appLE_fromSpec W.estrutura (isAffineOpen_top _) hU
    (localBaseLE W U)

abbrev AnalyticOpen := {p : projectiveAnalytification W // projectiveAnalytification_toScheme W p ∈ U}

theorem analyticOpen_range_subset (p : AnalyticOpen W U) :
    Set.range (localPointMorphism W p.1) ⊆ Set.range hU.fromSpec := by
  rw [hU.range_fromSpec]
  rintro x ⟨y,rfl⟩
  exact localPointMorphism_mem W p.1 U p.2 (Set.mem_univ y)

noncomputable def liftedAffinePoint (p : AnalyticOpen W U) :
    Spec (CommRingCat.of ℂ) ⟶ Spec Γ(W.X,U) :=
  IsOpenImmersion.lift hU.fromSpec (localPointMorphism W p.1) (analyticOpen_range_subset W U hU p)

theorem liftedAffinePoint_fac (p : AnalyticOpen W U) :
    liftedAffinePoint W U hU p ≫ hU.fromSpec = localPointMorphism W p.1 :=
  IsOpenImmersion.lift_fac _ _ _

theorem liftedAffinePoint_over (p : AnalyticOpen W U) :
    liftedAffinePoint W U hU p ≫ Spec.map (CommRingCat.ofHom (localBaseMap W U)) = 𝟙 _ := by
  rw [localBaseMap_spec W U hU, ← Category.assoc, liftedAffinePoint_fac, localPointMorphism_comp]

abbrev LocalAlgebraHom :=
  @AlgHom ℂ Γ(W.X,U) ℂ _ _ _ (localBaseMap W U).toAlgebra _

noncomputable def affinePointRingHom (p : AnalyticOpen W U) : Γ(W.X,U) →+* ℂ :=
    (Spec.preimage (liftedAffinePoint W U hU p)).hom

theorem affinePointRingHom_comp (p : AnalyticOpen W U) :
    (affinePointRingHom W U hU p).comp (localBaseMap W U) = RingHom.id ℂ := by
  have h := congrArg Spec.preimage (liftedAffinePoint_over W U hU p)
  rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at h
  exact congrArg CommRingCat.Hom.hom h

noncomputable def affinePointForward (p : AnalyticOpen W U) : LocalAlgebraHom W U := by
  letI := (localBaseMap W U).toAlgebra
  refine {toRingHom := affinePointRingHom W U hU p, commutes' := ?_}
  intro r
  exact DFunLike.congr_fun (affinePointRingHom_comp W U hU p) r

noncomputable def affinePointBackwardMorphism (e : LocalAlgebraHom W U) :
    Spec (CommRingCat.of ℂ) ⟶ W.X := by
  letI := (localBaseMap W U).toAlgebra
  exact Spec.map (CommRingCat.ofHom e.toRingHom) ≫ hU.fromSpec

theorem affinePointBackwardMorphism_over (e : LocalAlgebraHom W U) :
    affinePointBackwardMorphism W U hU e ≫ W.estrutura = 𝟙 _ := by
  letI := (localBaseMap W U).toAlgebra
  unfold affinePointBackwardMorphism
  rw [Category.assoc, ← localBaseMap_spec W U hU, ← Spec.map_comp, Spec.map_eq_id]
  apply CommRingCat.hom_ext
  ext r
  exact e.commutes r

noncomputable def affinePointBackward (e : LocalAlgebraHom W U) : AnalyticOpen W U := by
  let p := (projectiveAnalytification_equivComplexPoints W).symm
    ⟨affinePointBackwardMorphism W U hU e, affinePointBackwardMorphism_over W U hU e⟩
  refine ⟨p,?_⟩
  have hp : localPointMorphism W p = affinePointBackwardMorphism W U hU e := by
    unfold localPointMorphism p
    rw [Equiv.apply_symm_apply]
  rw [← projectiveAnalytification_complexPoint_eval W p]
  change localPointMorphism W p (IsLocalRing.closedPoint ℂ) ∈ U
  rw [hp]
  change affinePointBackwardMorphism W U hU e (IsLocalRing.closedPoint ℂ) ∈ (U : Set W.X)
  rw [← hU.range_fromSpec]
  letI := (localBaseMap W U).toAlgebra
  exact ⟨Spec.map (CommRingCat.ofHom e.toRingHom) (IsLocalRing.closedPoint ℂ),rfl⟩

theorem affinePointBackward_morphism (e : LocalAlgebraHom W U) :
    localPointMorphism W (affinePointBackward W U hU e).1 =
      affinePointBackwardMorphism W U hU e := by
  unfold affinePointBackward localPointMorphism
  rw [Equiv.apply_symm_apply]

noncomputable def affinePointEquiv : AnalyticOpen W U ≃ LocalAlgebraHom W U where
  toFun := affinePointForward W U hU
  invFun := affinePointBackward W U hU
  left_inv := by
    intro p
    apply Subtype.ext
    apply (projectiveAnalytification_equivComplexPoints W).injective
    apply Subtype.ext
    change localPointMorphism W (affinePointBackward W U hU (affinePointForward W U hU p)).1 =
      localPointMorphism W p.1
    rw [affinePointBackward_morphism]
    unfold affinePointBackwardMorphism affinePointForward affinePointRingHom
    change Spec.map (Spec.preimage (liftedAffinePoint W U hU p)) ≫ hU.fromSpec = _
    rw [Spec.map_preimage, liftedAffinePoint_fac]
  right_inv := by
    intro e
    letI := (localBaseMap W U).toAlgebra
    have hl : liftedAffinePoint W U hU (affinePointBackward W U hU e) = Spec.map (CommRingCat.ofHom e.toRingHom) := by
      rw [← cancel_mono hU.fromSpec, liftedAffinePoint_fac, affinePointBackward_morphism]
      rfl
    ext r
    change (Spec.preimage (liftedAffinePoint W U hU (affinePointBackward W U hU e))).hom r = e r
    rw [hl, Spec.preimage_map]
    rfl

/-- The affine point immediately recovered from a section ring agrees exactly
with the local evaluation used to construct the native implicit chart. -/
theorem affinePointForward_eq_localPointAlgHom (p : AnalyticOpen W U) :
    affinePointForward W U hU p = localPointAlgHom W p.1 U p.2 := by
  letI := (localBaseMap W U).toAlgebra
  let g := localPointMorphism W p.1
  let b := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
  have hspec :
      Spec.map (g.appLE U ⊤ (localPointMorphism_mem W p.1 U p.2) ≫ b) ≫ hU.fromSpec = g := by
    rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec g hU (isAffineOpen_top _)]
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp]
    simp [b]
  have hr : liftedAffinePoint W U hU p = Spec.map (g.appLE U ⊤ (localPointMorphism_mem W p.1 U p.2) ≫ b) := by
    rw [← cancel_mono hU.fromSpec, liftedAffinePoint_fac, hspec]
  ext r
  change (Spec.preimage (liftedAffinePoint W U hU p)).hom r =
    (g.appLE U ⊤ (localPointMorphism_mem W p.1 U p.2) ≫ b).hom r
  rw [hr, Spec.preimage_map]

open ATK.HodgePresentationTopology20261231
/-- Exact set correspondence with the full vector residual of the native
standard-smooth presentation on the actual scheme open. -/
noncomputable def localAnalyticResidualEquiv (p : projectiveAnalytification W)
    (L : LocalPresentationAt W p) :
    AnalyticOpen W L.U ≃
      (letI := L.varsFintype
       letI := L.relsFintype
       letI := (localBaseMap W L.U).toAlgebra
       ResidualZero L.presentation) := by
  letI := L.varsFintype
  letI := L.relsFintype
  letI := (localBaseMap W L.U).toAlgebra
  exact (affinePointEquiv W L.U L.affine).trans (presentationComplexPointsEquiv L.presentation)

theorem analyticOpen_isOpen :
    IsOpen ((projectiveAnalytification_toScheme W) ⁻¹' (U : Set W.X)) :=
  U.2.preimage (projectiveAnalytification_toScheme_continuous W)

theorem localAnalyticResidualEquiv_at_center (p : projectiveAnalytification W)
    (L : LocalPresentationAt W p) :
    letI := L.varsFintype
    letI := L.relsFintype
    letI := (localBaseMap W L.U).toAlgebra
    (localAnalyticResidualEquiv W p L ⟨p,L.mem⟩).1 =
      pointCoordinates L.presentation (localPointAlgHom W p L.U L.mem) := by
  letI := L.varsFintype
  letI := L.relsFintype
  letI := (localBaseMap W L.U).toAlgebra
  change pointCoordinates L.presentation (affinePointForward W L.U L.affine ⟨p,L.mem⟩) = _
  rw [affinePointForward_eq_localPointAlgHom]

#print axioms localBaseMap_spec
#print axioms AnalyticOpen
#print axioms analyticOpen_range_subset
#print axioms liftedAffinePoint
#print axioms liftedAffinePoint_fac
#print axioms liftedAffinePoint_over
#print axioms LocalAlgebraHom
#print axioms affinePointRingHom
#print axioms affinePointRingHom_comp
#print axioms affinePointForward
#print axioms affinePointBackwardMorphism
#print axioms affinePointBackwardMorphism_over
#print axioms affinePointBackward
#print axioms affinePointBackward_morphism
#print axioms affinePointEquiv
#print axioms affinePointForward_eq_localPointAlgHom
#print axioms localAnalyticResidualEquiv
#print axioms analyticOpen_isOpen
#print axioms localAnalyticResidualEquiv_at_center
end
end ATK.HodgeAffinePointTransport20261231
