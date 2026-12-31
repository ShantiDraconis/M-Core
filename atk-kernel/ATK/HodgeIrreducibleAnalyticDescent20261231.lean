import ATK.HodgeComponentIncidence20261231
import Mathlib.Topology.Connected.Clopen

open AlgebraicGeometry CategoryTheory Topology
open ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
open ATK.HodgeGlobalEvaluation20261231 ATK.HodgeDegreeZeroClassMap20261230
open ATK.HodgeComponentIncidence20261231
open ATK.HodgeComponentsZero20261230
open ATK.HodgeOfficialCycleLinear
open scoped BigOperators

namespace ATK.HodgeIrreducibleAnalyticDescent20261231
noncomputable section
variable (W : VariedadeProjetivaLisa)

/-- The remaining local analytic condition: paths on the complex points of
each generic closure, rather than on the full algebraic connected component. -/
def GenericClosurePathConnected : Prop :=
  ∀ g : GenericPoint W,
    IsPathConnected {p : CanonicalPoint W |
      projectiveAnalytification_toScheme W p ∈ closure {g.1}}

theorem generic_label_of_point (h : GenericClosurePathConnected W)
    (g : GenericPoint W) (p : CanonicalPoint W)
    (hp : projectiveAnalytification_toScheme W p ∈ closure {g.1}) :
    ZerothHomotopy.mk p = genericAnalyticAssignment W g := by
  obtain ⟨path,_⟩ := (h g).joinedIn p hp (genericSpecializingPoint W g)
    (genericSpecializingPoint_mem W g)
  exact ZerothHomotopy.sound path

/-- Exact local criterion: labels are constant on the complex points of
each generic closure. Paths need not be confined to the closure. -/
def GenericLabelConstant : Prop :=
  ∀ (g : GenericPoint W) (p : CanonicalPoint W),
    projectiveAnalytification_toScheme W p ∈ closure {g.1} →
      ZerothHomotopy.mk p = genericAnalyticAssignment W g

theorem genericLabelConstant_of_paths (h : GenericClosurePathConnected W) :
    GenericLabelConstant W :=
  generic_label_of_point W h

/-- The exact common-point incidence transport: an algebraic intersection
of two generic closures contains an actual complex point. -/
theorem generic_labels_agree_of_intersection (h : GenericLabelConstant W)
    (g k : GenericPoint W)
    (hex : (closure ({g.1} : Set W.X) ∩ closure {k.1}).Nonempty) :
    genericAnalyticAssignment W g = genericAnalyticAssignment W k := by
  obtain ⟨p,hp⟩ := projectiveAnalytification_meets W
    (closure ({g.1} : Set W.X) ∩ closure {k.1}) hex
      (isClosed_closure.inter isClosed_closure).isLocallyClosed
  exact (h g p hp.1).symm.trans
    (h k p hp.2)

/-- Algebraic locus of all irreducible components bearing one analytic label. -/
def labeledLocus (a : ZerothHomotopy (CanonicalPoint W)) : Set W.X :=
  ⋃ g : {g : GenericPoint W // genericAnalyticAssignment W g = a}, closure {g.1.1}

def otherLocus (a : ZerothHomotopy (CanonicalPoint W)) : Set W.X :=
  ⋃ g : {g : GenericPoint W // genericAnalyticAssignment W g ≠ a}, closure {g.1.1}

theorem labeledLocus_closed (a : ZerothHomotopy (CanonicalPoint W)) :
    IsClosed (labeledLocus W a) := by
  unfold labeledLocus
  letI := genericPoint_finite W
  exact isClosed_iUnion_of_finite fun _ => isClosed_closure

theorem otherLocus_closed (a : ZerothHomotopy (CanonicalPoint W)) :
    IsClosed (otherLocus W a) := by
  unfold otherLocus
  letI := genericPoint_finite W
  exact isClosed_iUnion_of_finite fun _ => isClosed_closure

theorem labeledLocus_compl (h : GenericLabelConstant W)
    (a : ZerothHomotopy (CanonicalPoint W)) :
    (labeledLocus W a)ᶜ = otherLocus W a := by
  classical
  unfold labeledLocus otherLocus
  ext x
  constructor
  · intro hx
    obtain ⟨g,hg⟩ := generic_of_component W x
    by_cases ha : genericAnalyticAssignment W g = a
    · exact False.elim (hx (Set.mem_iUnion.mpr ⟨⟨g,ha⟩,hg⟩))
    · exact Set.mem_iUnion.mpr ⟨⟨g,ha⟩,hg⟩
  · intro hx hxa
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hxa
    have he := generic_labels_agree_of_intersection W h g.1 k.1 ⟨x,hg,hk⟩
    exact k.2 (he.symm.trans g.2)

theorem labeledLocus_clopen (h : GenericLabelConstant W)
    (a : ZerothHomotopy (CanonicalPoint W)) : IsClopen (labeledLocus W a) := by
  refine ⟨labeledLocus_closed W a,?_⟩
  rw [← isClosed_compl_iff, labeledLocus_compl W h a]
  exact otherLocus_closed W a

theorem labeledLocus_analytic_mem_iff (h : GenericLabelConstant W)
    (a : ZerothHomotopy (CanonicalPoint W)) (p : CanonicalPoint W) :
    projectiveAnalytification_toScheme W p ∈ labeledLocus W a ↔ ZerothHomotopy.mk p = a := by
  unfold labeledLocus
  constructor
  · intro hp
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hp
    exact (h g.1 p hg).trans g.2
  · intro hp
    obtain ⟨g,hg⟩ := generic_of_component W (projectiveAnalytification_toScheme W p)
    exact Set.mem_iUnion.mpr ⟨⟨g,(h g p hg).symm.trans hp⟩,hg⟩

/-- Irreducible-locus connectivity suffices for the global non-splitting
producer, using algebraic closed intersections and finiteness, not assuming the
global comparison theorem. -/
theorem componentInjective_of_genericLabelConstant
    (h : GenericLabelConstant W) : Function.Injective (toAlgebraicComponent W) := by
  intro a b hab
  obtain ⟨p,rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨q,rfl⟩ := ZerothHomotopy.mk_surjective b
  rw [toAlgebraicComponent_mk,toAlgebraicComponent_mk,ConnectedComponents.coe_eq_coe'] at hab
  let A := labeledLocus W (ZerothHomotopy.mk q)
  have hq : projectiveAnalytification_toScheme W q ∈ A :=
    (labeledLocus_analytic_mem_iff W h _ q).mpr rfl
  have hp : projectiveAnalytification_toScheme W p ∈ A :=
    (labeledLocus_clopen W h _).connectedComponent_subset hq hab
  exact (labeledLocus_analytic_mem_iff W h _ p).mp hp

theorem genericLabelConstant_of_componentInjective
    (h : Function.Injective (toAlgebraicComponent W)) : GenericLabelConstant W := by
  intro g p hp
  apply h
  rw [toAlgebraicComponent_mk, genericAssignment_commutes]
  exact sameConnectedComponent_of_specialization W hp

theorem componentInjective_iff_genericLabelConstant :
    Function.Injective (toAlgebraicComponent W) ↔ GenericLabelConstant W :=
  ⟨genericLabelConstant_of_componentInjective W, componentInjective_of_genericLabelConstant W⟩

/-- Failure of global non-splitting has an exact localized witness,
not merely a numerical discrepancy in component counts. -/
theorem splitting_iff_generic_obstruction :
    ¬ Function.Injective (toAlgebraicComponent W) ↔
      ∃ (g : GenericPoint W) (p : CanonicalPoint W),
        projectiveAnalytification_toScheme W p ∈ closure {g.1} ∧
          ZerothHomotopy.mk p ≠ genericAnalyticAssignment W g := by
  classical
  rw [componentInjective_iff_genericLabelConstant]
  unfold GenericLabelConstant
  push Not
  rfl

/-- A localized splitting witness explicitly produces the delta class
that cannot be pulled back from algebraic connected components. -/
theorem generic_obstruction_excludes_component_class
    (g : GenericPoint W) (p : CanonicalPoint W)
    (hp : projectiveAnalytification_toScheme W p ∈ closure {g.1})
    (hne : ZerothHomotopy.mk p ≠ genericAnalyticAssignment W g) :
    ¬ ∃ f, algebraicH0Pullback W f =
      componentClass (canonicalTop W) (ZerothHomotopy.mk p) := by
  rintro ⟨f,hf⟩
  have he : toAlgebraicComponent W (ZerothHomotopy.mk p) =
      toAlgebraicComponent W (genericAnalyticAssignment W g) := by
    rw [toAlgebraicComponent_mk,genericAssignment_commutes]
    exact sameConnectedComponent_of_specialization W hp
  have hi := algebraicH0Pullback_coordinate W f (ZerothHomotopy.mk p)
  have hj := algebraicH0Pullback_coordinate W f (genericAnalyticAssignment W g)
  rw [hf,componentCoordinate_self] at hi
  rw [hf,componentCoordinate_other _ _ _ hne] at hj
  rw [he,← hj] at hi
  exact one_ne_zero hi

theorem componentInjective_of_genericClosurePathConnected
    (h : GenericClosurePathConnected W) : Function.Injective (toAlgebraicComponent W) :=
  componentInjective_of_genericLabelConstant W (genericLabelConstant_of_paths W h)

theorem official_degree_zero_of_genericClosurePathConnected
    {C : ConstrucoesHodge} (hC : Coerente C)
    (e : CanonicalPoint W ≃ₜ C.an W)
    (h : GenericClosurePathConnected W)
    (hn : ∀ (g : GenericPoint W),
        C.cl W 0 (codimSingletonCycle W g.1 1) =
          HodgeComponentsZero20261230.componentClass (C.an W)
            (ZerothHomotopy.mk (e (genericSpecializingPoint W g))))
    (a : H2p (C.an W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, C.cl W 0 z = a :=
  official_degree_zero_of_componentIncidence W hC e
    (componentInjective_of_genericClosurePathConnected W h) hn a

/-- One normalized generic cycle per path component suffices.  The
unused generic cycles need not be normalized at all. -/
theorem official_degree_zero_of_selected_normalization
    {C : ConstrucoesHodge} (hC : Coerente C)
    (e : CanonicalPoint W ≃ₜ C.an W)
    (h : GenericLabelConstant W)
    (s : ZerothHomotopy (C.an W) → GenericPoint W)
    (hn : ∀ i, C.cl W 0 (codimSingletonCycle W (s i).1 1) =
      componentClass (C.an W) i)
    (a : H2p (C.an W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, C.cl W 0 z = a := by
  classical
  letI := genericPoint_finite W
  have hs : Function.Surjective (mapPathComponents e ∘ genericAnalyticAssignment W) :=
    (mapPathComponents_surjective e).comp (genericAssignment_surjective_of_componentInjective W
      (componentInjective_of_genericLabelConstant W h))
  letI : Finite (ZerothHomotopy (C.an W)) := Finite.of_surjective _ hs
  letI : Fintype (ZerothHomotopy (C.an W)) := Fintype.ofFinite _
  let z : AlgebraicCycle W.X ℚ :=
    ∑ i, componentCoordinate (C.an W) i a • codimSingletonCycle W (s i).1 1
  have hz : z ∈ ciclosCodimSubmodule W.X 0 := by
    unfold z
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (codimSingletonCycle_codim W 0 (s i).1 (s i).2 1)
  refine ⟨z,hz,?_⟩
  change clLinear hC W 0 z = a
  unfold z
  rw [map_sum]
  calc
    _ = ∑ i, componentCoordinate (C.an W) i a • componentClass (C.an W) i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      change _ • C.cl W 0 (codimSingletonCycle W (s i).1 1) = _
      rw [hn i]
    _ = a := components_reconstruct (C.an W) a

#print axioms GenericClosurePathConnected
#print axioms generic_label_of_point
#print axioms GenericLabelConstant
#print axioms genericLabelConstant_of_paths
#print axioms componentInjective_of_genericLabelConstant
#print axioms genericLabelConstant_of_componentInjective
#print axioms componentInjective_iff_genericLabelConstant
#print axioms splitting_iff_generic_obstruction
#print axioms generic_obstruction_excludes_component_class
#print axioms generic_labels_agree_of_intersection
#print axioms labeledLocus
#print axioms otherLocus
#print axioms labeledLocus_closed
#print axioms otherLocus_closed
#print axioms labeledLocus_compl
#print axioms labeledLocus_clopen
#print axioms labeledLocus_analytic_mem_iff
#print axioms componentInjective_of_genericClosurePathConnected
#print axioms official_degree_zero_of_genericClosurePathConnected
#print axioms official_degree_zero_of_selected_normalization
end
end ATK.HodgeIrreducibleAnalyticDescent20261231
