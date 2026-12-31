import ATK.HodgeGlobalEvaluation20261231
import ATK.HodgeDegreeZeroClassMap20261230

open AlgebraicGeometry CategoryTheory Topology
open ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
open ATK.HodgeGlobalEvaluation20261231 ATK.HodgeDegreeZeroClassMap20261230
namespace ATK.HodgeComponentIncidence20261231
noncomputable section

variable (W : VariedadeProjetivaLisa)

def toAlgebraicComponent : ZerothHomotopy (CanonicalPoint W) → ConnectedComponents W.X :=
  (canonicalToScheme_continuous W).connectedComponentsMap ∘ ZerothHomotopy.toConnectedComponents

theorem toAlgebraicComponent_mk (p : CanonicalPoint W) :
    toAlgebraicComponent W (.mk p) =
      ConnectedComponents.mk (projectiveAnalytification_toScheme W p) := rfl

theorem toAlgebraicComponent_surjective :
    Function.Surjective (toAlgebraicComponent W) := by
  intro q
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨p,hp⟩ := projectiveAnalytification_meets W (connectedComponent x)
    ⟨x,mem_connectedComponent⟩ isClosed_connectedComponent.isLocallyClosed
  refine ⟨ZerothHomotopy.mk (X := CanonicalPoint W) p,?_⟩
  change ConnectedComponents.mk (projectiveAnalytification_toScheme W p) = ConnectedComponents.mk x
  rw [ConnectedComponents.coe_eq_coe']
  exact hp

theorem generic_of_component (x : W.X) :
    ∃ g : GenericPoint W, x ∈ closure {g.1} := by
  let I := irreducibleComponent x
  have hI : I ∈ irreducibleComponents W.X := irreducibleComponent_mem_irreducibleComponents x
  let g := hI.1.genericPoint
  have hg : closure {g} = I :=
    hI.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ hI)
  have hmax : @IsMax W.X (specializationOrder W.X).toLE g := by
    letI := specializationOrder W.X
    intro y hy
    change y ⤳ g at hy
    have hsub := hy.closure_subset
    rw [hg] at hsub
    have he := hI.2 isIrreducible_singleton.closure hsub
    have hgy : closure {y} = closure {g} := by rw [hg]; exact he.antisymm hsub
    change g ⤳ y
    rw [specializes_iff_closure_subset, hgy]
  have hdim : ringKrullDim (W.X.presheaf.stalk g) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight]
    letI := specializationOrder W.X
    have hh : Order.coheight g = 0 := Order.coheight_eq_zero.mpr hmax
    exact_mod_cast hh
  exact ⟨⟨g,hdim⟩,by rw [hg]; exact mem_irreducibleComponent⟩

theorem sameConnectedComponent_of_specialization {g x : W.X} (h : x ∈ closure {g}) :
    ConnectedComponents.mk x = ConnectedComponents.mk g := by
  rw [ConnectedComponents.coe_eq_coe']
  exact (isIrreducible_singleton.closure.isConnected.subset_connectedComponent
    (subset_closure (Set.mem_singleton g))) h

def genericAlgebraicComponent (g : GenericPoint W) : ConnectedComponents W.X :=
  ConnectedComponents.mk g.1

theorem genericAlgebraicComponent_surjective :
    Function.Surjective (genericAlgebraicComponent W) := by
  intro q
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨g,hg⟩ := generic_of_component W x
  exact ⟨g,(sameConnectedComponent_of_specialization W hg).symm⟩

def genericSpecializingPoint (g : GenericPoint W) : CanonicalPoint W :=
  Classical.choose (projectiveAnalytification_specializes W g.1)

theorem genericSpecializingPoint_mem (g : GenericPoint W) :
    projectiveAnalytification_toScheme W (genericSpecializingPoint W g) ∈ closure {g.1} :=
  Classical.choose_spec (projectiveAnalytification_specializes W g.1)

def genericAnalyticAssignment (g : GenericPoint W) : ZerothHomotopy (CanonicalPoint W) :=
  ZerothHomotopy.mk (genericSpecializingPoint W g)

theorem genericAssignment_commutes (g : GenericPoint W) :
    toAlgebraicComponent W (genericAnalyticAssignment W g) = genericAlgebraicComponent W g := by
  rw [genericAnalyticAssignment,toAlgebraicComponent_mk]
  exact sameConnectedComponent_of_specialization W (genericSpecializingPoint_mem W g)

theorem genericAssignment_surjective_of_componentInjective
    (h : Function.Injective (toAlgebraicComponent W)) :
    Function.Surjective (genericAnalyticAssignment W) := by
  intro a
  obtain ⟨g,hg⟩ := genericAlgebraicComponent_surjective W (toAlgebraicComponent W a)
  exact ⟨g,h ((genericAssignment_commutes W g).trans hg)⟩

theorem componentFiber_eq_pathComponent (h : Function.Injective (toAlgebraicComponent W))
    (p : CanonicalPoint W) :
    {q : CanonicalPoint W | projectiveAnalytification_toScheme W q ∈
      connectedComponent (projectiveAnalytification_toScheme W p)} = pathComponent p := by
  ext q
  constructor
  · intro hq
    have he : toAlgebraicComponent W (.mk q) = toAlgebraicComponent W (.mk p) := by
      rw [toAlgebraicComponent_mk,toAlgebraicComponent_mk,ConnectedComponents.coe_eq_coe']
      exact hq
    have he' := h he
    rw [← ZerothHomotopy.preimage_singleton_eq_pathComponent]
    exact he'
  · intro hq
    have he := (canonicalToScheme_continuous W).mapsTo_pathComponent p hq
    exact pathComponent_subset_component _ he

theorem toAlgebraicComponent_injective_iff_fiberPathConnected :
    Function.Injective (toAlgebraicComponent W) ↔
      ∀ x : W.X, IsPathConnected {p : CanonicalPoint W |
        projectiveAnalytification_toScheme W p ∈ connectedComponent x} := by
  constructor
  · intro h x
    obtain ⟨p,hp⟩ := projectiveAnalytification_meets W (connectedComponent x)
      ⟨x,mem_connectedComponent⟩ isClosed_connectedComponent.isLocallyClosed
    let q : CanonicalPoint W := p
    have hEq := connectedComponent_eq hp
    rw [hEq]
    change IsPathConnected {p : CanonicalPoint W | projectiveAnalytification_toScheme W p ∈
      connectedComponent (projectiveAnalytification_toScheme W q)}
    rw [componentFiber_eq_pathComponent W h]
    exact isPathConnected_pathComponent
  · intro h a b hab
    obtain ⟨p,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨q,rfl⟩ := ZerothHomotopy.mk_surjective b
    rw [toAlgebraicComponent_mk,toAlgebraicComponent_mk,ConnectedComponents.coe_eq_coe'] at hab
    have hpath := (h (projectiveAnalytification_toScheme W q)).joinedIn p hab q mem_connectedComponent
    obtain ⟨path,_⟩ := hpath
    exact ZerothHomotopy.sound path

theorem algebraicConnectedComponents_finite : Finite (ConnectedComponents W.X) := by
  letI := genericPoint_finite W
  exact Finite.of_surjective _ (genericAlgebraicComponent_surjective W)

theorem analyticPathComponents_finite_of_componentInjective
    (h : Function.Injective (toAlgebraicComponent W)) : Finite (ZerothHomotopy (CanonicalPoint W)) := by
  letI := algebraicConnectedComponents_finite W
  exact Finite.of_injective _ h

def mapPathComponents {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (ZerothHomotopy.mk ∘ e) (fun _ _ p => ZerothHomotopy.sound (p.map e.continuous))

theorem mapPathComponents_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Function.Surjective (mapPathComponents e) := by
  intro a
  obtain ⟨p,rfl⟩ := ZerothHomotopy.mk_surjective a
  refine ⟨ZerothHomotopy.mk (e.symm p),?_⟩
  simp [mapPathComponents]

/-- Actual degree-zero consumer: no abstract surjective generic-point map,
compactness assumption, or separate existence of finitely many components is
required.  Only geometric non-splitting and normalization remain. -/
theorem official_degree_zero_of_componentIncidence
    {C : ConstrucoesHodge} (hC : Coerente C)
    (e : CanonicalPoint W ≃ₜ C.an W)
    (h : Function.Injective (toAlgebraicComponent W))
    (hn : ∀ (g : GenericPoint W),
        C.cl W 0 (codimSingletonCycle W g.1 1) =
          HodgeComponentsZero20261230.componentClass (C.an W)
            (ZerothHomotopy.mk (e (genericSpecializingPoint W g))))
    (a : H2p (C.an W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, C.cl W 0 z = a := by
  let τ := mapPathComponents e ∘ genericAnalyticAssignment W
  have hτ : Function.Surjective τ :=
    (mapPathComponents_surjective e).comp (genericAssignment_surjective_of_componentInjective W h)
  apply official_degree_zero_from_genericPoints hC W τ hτ _ a
  intro x hx
  exact hn ⟨x,hx⟩

/-- The rational cohomology classes supplied by locally constant functions
on the *algebraic connected components*, pulled back to actual analytic H⁰. -/
abbrev canonicalTop : TopCat.{0} := TopCat.of (CanonicalPoint W)

def algebraicH0Pullback (g : ConnectedComponents W.X → ℚ) : H2p (canonicalTop W) 0 :=
  (Finsupp.lsum ℚ (fun i => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (g (toAlgebraicComponent W i)))).comp
    (HodgeComponentsZero20261230.Hsing0ComponentsEquiv (canonicalTop W)).toLinearMap

theorem algebraicH0Pullback_coordinate (g : ConnectedComponents W.X → ℚ)
    (i : ZerothHomotopy (CanonicalPoint W)) :
    HodgeComponentsZero20261230.componentCoordinate (canonicalTop W) i (algebraicH0Pullback W g) =
      g (toAlgebraicComponent W i) := by
  change ((Finsupp.lsum ℚ (fun j => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (g (toAlgebraicComponent W j)))) 
    ((HodgeComponentsZero20261230.Hsing0ComponentsEquiv (canonicalTop W))
      ((HodgeComponentsZero20261230.Hsing0ComponentsEquiv (canonicalTop W)).symm (Finsupp.single i 1)))) = _
  rw [LinearEquiv.apply_symm_apply, Finsupp.lsum_single]
  simp

theorem algebraicH0Pullback_injective : Function.Injective (algebraicH0Pullback W) := by
  intro g h he
  funext c
  obtain ⟨i,rfl⟩ := toAlgebraicComponent_surjective W c
  rw [← algebraicH0Pullback_coordinate W g,← algebraicH0Pullback_coordinate W h,he]

theorem algebraicH0Pullback_surjective_iff_componentInjective :
    Function.Surjective (algebraicH0Pullback W) ↔ Function.Injective (toAlgebraicComponent W) := by
  classical
  constructor
  · intro hs i j hij
    by_contra hne
    obtain ⟨g,hg⟩ := hs (HodgeComponentsZero20261230.componentClass (canonicalTop W) i)
    have hi := algebraicH0Pullback_coordinate W g i
    have hj := algebraicH0Pullback_coordinate W g j
    rw [hg,HodgeComponentsZero20261230.componentCoordinate_self] at hi
    rw [hg,HodgeComponentsZero20261230.componentCoordinate_other _ _ _ hne] at hj
    rw [hij,← hj] at hi
    exact one_ne_zero hi
  · intro hi a
    let s := Function.surjInv (toAlgebraicComponent_surjective W)
    have hs := Function.rightInverse_surjInv (toAlgebraicComponent_surjective W)
    refine ⟨fun c => HodgeComponentsZero20261230.componentCoordinate (canonicalTop W) (s c) a,?_⟩
    apply HodgeComponentsZero20261230.componentCoordinates_injective
    intro i
    rw [algebraicH0Pullback_coordinate]
    rw [show s (toAlgebraicComponent W i) = i from hi (hs _)]

#print axioms canonicalTop
#print axioms algebraicH0Pullback
#print axioms algebraicH0Pullback_coordinate
#print axioms algebraicH0Pullback_injective
#print axioms algebraicH0Pullback_surjective_iff_componentInjective

#print axioms componentFiber_eq_pathComponent
#print axioms toAlgebraicComponent_injective_iff_fiberPathConnected
#print axioms algebraicConnectedComponents_finite
#print axioms analyticPathComponents_finite_of_componentInjective
#print axioms mapPathComponents
#print axioms mapPathComponents_surjective
#print axioms official_degree_zero_of_componentIncidence

#print axioms toAlgebraicComponent
#print axioms toAlgebraicComponent_mk
#print axioms toAlgebraicComponent_surjective
#print axioms generic_of_component
#print axioms sameConnectedComponent_of_specialization
#print axioms genericAlgebraicComponent
#print axioms genericAlgebraicComponent_surjective
#print axioms genericSpecializingPoint
#print axioms genericSpecializingPoint_mem
#print axioms genericAnalyticAssignment
#print axioms genericAssignment_commutes
#print axioms genericAssignment_surjective_of_componentInjective

end
end ATK.HodgeComponentIncidence20261231

