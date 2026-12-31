import ATK.HodgeIrreducibleAnalyticDescent20261231
import Mathlib.Topology.Algebra.MvPolynomial

open AlgebraicGeometry CategoryTheory Topology MvPolynomial
open ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
open ATK.HodgeSubmersiveAnalytic20261230
open ATK.HodgeGlobalEvaluation20261231 ATK.HodgeAffineEvaluationTopology20261231
open ATK.HodgeComponentIncidence20261231 ATK.HodgeIrreducibleAnalyticDescent20261231
open ATK.HodgeComponentsZero20261230 ATK.HodgeDegreeZeroClassMap20261230

namespace ATK.HodgePolynomialAtlas20261231
noncomputable section

/-- Actual polynomial-algebra affine charts have a path-connected analytic
evaluation space, from the continuous surjection by freely chosen coordinates. -/
theorem polynomialChart_pathConnected {S : Type*} [CommRing S] [Algebra ℂ S]
    {d : ℕ} (a : MvPolynomial (Fin d) ℂ ≃ₐ[ℂ] S) :
    PathConnectedSpace (ComplexPoint S) := by
  let f : (Fin d → ℂ) → ComplexPoint S := fun x => ⟨(aeval x).comp a.symm.toAlgHom⟩
  have hc : Continuous f := by
    rw [continuous_complexPoint_iff]
    intro s
    change Continuous (fun x : Fin d → ℂ => aeval x (a.symm s))
    simp only [aeval_eq_eval]
    exact MvPolynomial.continuous_eval (a.symm s)
  have hs : Function.Surjective f := by
    intro p
    refine ⟨fun i => p.hom (a (X i)), ?_⟩
    apply congrArg ComplexPoint.mk
    have h : (aeval (fun i => p.hom (a (X i)))) = p.hom.comp a.toAlgHom := by
      ext i
      simp
    change (aeval (fun i => p.hom (a (X i)))).comp a.symm.toAlgHom = p.hom
    rw [h]
    ext s
    simp
  exact hs.pathConnectedSpace hc

variable (W : VariedadeProjetivaLisa)
local instance localSectionAlgebra (U : W.X.Opens) : Algebra ℂ Γ(W.X,U) :=
  (localBaseMap W U).toAlgebra

/-- Every algebraic point is covered by an actual affine chart with
polynomial coordinate algebra. This is an explicit algebro-geometric
sector (e.g. suitable smooth toric atlases), not a hypothesis on the desired
analytic component map. -/
def PolynomialAtlas : Prop :=
  ∀ x : W.X, ∃ (U : W.X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (d : ℕ),
    Nonempty (MvPolynomial (Fin d) ℂ ≃ₐ[ℂ] Γ(W.X,U))

def GoodChart := {U : W.X.Opens // Nonempty (IsAffineOpen U) ∧
  ∃ d : ℕ, Nonempty (MvPolynomial (Fin d) ℂ ≃ₐ[ℂ] Γ(W.X,U))}

theorem chartAffine (U : GoodChart W) : IsAffineOpen U.1 := U.2.1.some

theorem goodChart_pathConnected (U : GoodChart W) : PathConnectedSpace (Chart W U.1) := by
  obtain ⟨d,⟨a⟩⟩ := U.2.2
  exact polynomialChart_pathConnected a

def chartLabel (U : GoodChart W) : ZerothHomotopy (CanonicalPoint W) :=
  letI : Nonempty (Chart W U.1) := (goodChart_pathConnected W U).nonempty
  ZerothHomotopy.mk (point W U.1 (chartAffine W U) (Classical.arbitrary (Chart W U.1)))

theorem point_label_of_goodChart (U : GoodChart W) (p : CanonicalPoint W)
    (hp : projectiveAnalytification_toScheme W p ∈ U.1) :
    ZerothHomotopy.mk p = chartLabel W U := by
  letI := goodChart_pathConnected W U
  letI : Nonempty (Chart W U.1) := (goodChart_pathConnected W U).nonempty
  unfold chartLabel
  rw [← point_eval W U.1 (chartAffine W U) p hp]
  obtain ⟨path⟩ := PathConnectedSpace.joined
    (eval W U.1 (chartAffine W U) p hp) (Classical.arbitrary (Chart W U.1))
  exact ZerothHomotopy.sound (path.map (point_continuous W U.1 (chartAffine W U)))

theorem chartLabel_agrees (U V : GoodChart W) (x : W.X)
    (hx : x ∈ U.1) (hy : x ∈ V.1) : chartLabel W U = chartLabel W V := by
  obtain ⟨p,hp⟩ := projectiveAnalytification_meets W
    ((U.1 : Set W.X) ∩ (V.1 : Set W.X)) ⟨x,hx,hy⟩
    (U.1.isOpen.inter V.1.isOpen).isLocallyClosed
  exact (point_label_of_goodChart W U p hp.1).symm.trans
    (point_label_of_goodChart W V p hp.2)

theorem atlas_cover (h : PolynomialAtlas W) (x : W.X) :
    ∃ U : GoodChart W, x ∈ U.1 := by
  obtain ⟨U,hU,hx,d,ha⟩ := h x
  exact ⟨⟨U,⟨⟨hU⟩,d,ha⟩⟩,hx⟩

def chartLocus (a : ZerothHomotopy (CanonicalPoint W)) : Set W.X :=
  ⋃ U : {U : GoodChart W // chartLabel W U = a}, (U.1.1 : Set W.X)

theorem chartLocus_open (a : ZerothHomotopy (CanonicalPoint W)) :
    IsOpen (chartLocus W a) :=
  isOpen_iUnion fun U => U.1.1.isOpen

theorem chartLocus_clopen (h : PolynomialAtlas W)
    (a : ZerothHomotopy (CanonicalPoint W)) : IsClopen (chartLocus W a) := by
  refine ⟨?_,chartLocus_open W a⟩
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U,hU⟩ := atlas_cover W h x
  apply Filter.mem_of_superset (U.1.isOpen.mem_nhds hU)
  intro y hy hya
  obtain ⟨V,hV⟩ := Set.mem_iUnion.mp hya
  have he := chartLabel_agrees W U V.1 y hy hV
  exact hx (Set.mem_iUnion.mpr ⟨⟨U,he.trans V.2⟩,hU⟩)

theorem chartLocus_mem_iff (h : PolynomialAtlas W)
    (a : ZerothHomotopy (CanonicalPoint W)) (p : CanonicalPoint W) :
    projectiveAnalytification_toScheme W p ∈ chartLocus W a ↔ ZerothHomotopy.mk p = a := by
  constructor
  · intro hp
    obtain ⟨U,hU⟩ := Set.mem_iUnion.mp hp
    exact (point_label_of_goodChart W U.1 p hU).trans U.2
  · intro hp
    obtain ⟨U,hU⟩ := atlas_cover W h (projectiveAnalytification_toScheme W p)
    exact Set.mem_iUnion.mpr ⟨⟨U,(point_label_of_goodChart W U p hU).symm.trans hp⟩,hU⟩

/-- Global non-splitting on the algebraically specified polynomial-atlas
sector. Does not assume generic-closure analytic connectivity. -/
theorem componentInjective_of_polynomialAtlas (h : PolynomialAtlas W) :
    Function.Injective (toAlgebraicComponent W) := by
  intro a b hab
  obtain ⟨p,rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨q,rfl⟩ := ZerothHomotopy.mk_surjective b
  rw [toAlgebraicComponent_mk,toAlgebraicComponent_mk,ConnectedComponents.coe_eq_coe'] at hab
  have hq := (chartLocus_mem_iff W h (ZerothHomotopy.mk q) q).mpr rfl
  have hp := (chartLocus_clopen W h (ZerothHomotopy.mk q)).connectedComponent_subset hq hab
  exact (chartLocus_mem_iff W h _ p).mp hp

theorem genericLabelConstant_of_polynomialAtlas (h : PolynomialAtlas W) :
    GenericLabelConstant W :=
  genericLabelConstant_of_componentInjective W (componentInjective_of_polynomialAtlas W h)

/-- Intrinsic cycle class on the canonical H⁰, with the actual generic point
and its uniquely determined geometric component. -/
def atlasCanonicalCycleMap : AlgebraicCycle W.X ℚ →ₗ[ℚ] H2p (canonicalTop W) 0 :=
  degreeZeroCycleMap W (canonicalTop W) (genericAnalyticAssignment W)

theorem atlasCanonicalCycleMap_surjective (h : PolynomialAtlas W)
    (a : H2p (canonicalTop W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, atlasCanonicalCycleMap W z = a :=
  degreeZeroCycleMap_surjective_of_genericPoints W _ _
    (genericAssignment_surjective_of_componentInjective W
      (componentInjective_of_polynomialAtlas W h)) a

theorem official_degree_zero_of_polynomialAtlas {C : ConstrucoesHodge} (hC : Coerente C)
    (e : CanonicalPoint W ≃ₜ C.an W)
    (h : PolynomialAtlas W)
    (hn : ∀ (g : GenericPoint W),
        C.cl W 0 (codimSingletonCycle W g.1 1) =
          componentClass (C.an W)
            (ZerothHomotopy.mk (e (genericSpecializingPoint W g))))
    (a : H2p (C.an W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, C.cl W 0 z = a :=
  official_degree_zero_of_componentIncidence W hC e
    (componentInjective_of_polynomialAtlas W h) hn a

#print axioms polynomialChart_pathConnected
#print axioms PolynomialAtlas
#print axioms GoodChart
#print axioms chartAffine
#print axioms goodChart_pathConnected
#print axioms chartLabel
#print axioms point_label_of_goodChart
#print axioms chartLabel_agrees
#print axioms atlas_cover
#print axioms chartLocus
#print axioms chartLocus_open
#print axioms chartLocus_clopen
#print axioms chartLocus_mem_iff
#print axioms componentInjective_of_polynomialAtlas
#print axioms genericLabelConstant_of_polynomialAtlas
#print axioms atlasCanonicalCycleMap
#print axioms atlasCanonicalCycleMap_surjective
#print axioms official_degree_zero_of_polynomialAtlas

end
end ATK.HodgePolynomialAtlas20261231
