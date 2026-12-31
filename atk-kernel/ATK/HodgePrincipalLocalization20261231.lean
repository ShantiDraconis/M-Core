import ATK.HodgePolynomialPrincipalOpen20261231
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Localization.Away.Basic

open MvPolynomial Topology
open ATK.HodgeAffineEvaluationTopology20261231
open ATK.HodgePolynomialPrincipalOpen20261231
namespace ATK.HodgePrincipalLocalization20261231
noncomputable section

variable {ι : Type*} [Finite ι]

/-- A nonzero defining polynomial has an actual complex point where it is nonzero. -/
theorem principalOpen_nonempty (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    {x : ι → ℂ | eval x p ≠ 0}.Nonempty := by
  classical
  by_contra hn
  apply hp
  have h : ∀ x : ι → ℂ, eval x p = 0 := by
    intro x
    by_contra hx
    exact hn ⟨x,hx⟩
  choose S hS using (fun i : ι => Infinite.exists_subset_card_eq ℂ (p.degreeOf i + 1))
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset p S
  · intro i
    rw [hS]
    omega
  · intro x _
    exact h x


/-- Actual polynomial coordinates restricted to the required nonzero locus
give the basic-open evaluation space of the coordinate algebra. -/
theorem polynomialBasicOpen_pathConnected {S : Type*} [CommRing S] [Algebra ℂ S]
    (a : MvPolynomial ι ℂ ≃ₐ[ℂ] S) (f : S) (hf : f ≠ 0) :
    PathConnectedSpace (basicOpenPoints f) := by
  let p := a.symm f
  have hp : p ≠ 0 := by
    intro h
    exact hf (a.symm.injective (h.trans (map_zero a.symm).symm))
  letI : PathConnectedSpace {x : ι → ℂ // eval x p ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.mp (principalOpen_isPathConnected p (principalOpen_nonempty p hp))
  let g : {x : ι → ℂ // eval x p ≠ 0} → basicOpenPoints f :=
    fun x => ⟨⟨(aeval x.1).comp a.symm.toAlgHom⟩, by
      change aeval x.1 (a.symm f) ≠ 0
      simpa only [aeval_eq_eval] using x.2⟩
  have hc : Continuous g := by
    apply Continuous.subtype_mk
    rw [continuous_complexPoint_iff]
    intro r
    change Continuous (fun x : {x : ι → ℂ // eval x p ≠ 0} => aeval x.1 (a.symm r))
    simp only [aeval_eq_eval]
    exact (MvPolynomial.continuous_eval (a.symm r)).comp continuous_subtype_val
  have hs : Function.Surjective g := by
    intro q
    let x : ι → ℂ := fun i => q.1.hom (a (X i))
    have h : aeval x = q.1.hom.comp a.toAlgHom := by
      ext i
      simp [x]
    have hx : eval x p ≠ 0 := by
      rw [← aeval_eq_eval, h]
      change q.1.hom (a (a.symm f)) ≠ 0
      rw [a.apply_symm_apply]
      exact q.2
    refine ⟨⟨x,hx⟩,?_⟩
    apply Subtype.ext
    apply congrArg ComplexPoint.mk
    change (aeval x).comp a.symm.toAlgHom = q.1.hom
    rw [h]
    ext r
    simp
  exact hs.pathConnectedSpace hc

/-- Actual away-localization of a polynomial algebra inherits the
path-connected evaluation space via the existing certified homeomorphism. -/
theorem polynomialLocalization_pathConnected (p : MvPolynomial ι ℂ) (hp : p ≠ 0)
    {S : Type*} [CommRing S] [Algebra ℂ S] [Algebra (MvPolynomial ι ℂ) S]
    [IsScalarTower ℂ (MvPolynomial ι ℂ) S] [IsLocalization.Away p S] :
    PathConnectedSpace (ComplexPoint S) := by
  letI : PathConnectedSpace (basicOpenPoints p) :=
    polynomialBasicOpen_pathConnected (AlgEquiv.refl : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ) p hp
  let e : ComplexPoint S ≃ₜ basicOpenPoints p := localizationBasicOpenHomeomorph p
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

open AlgebraicGeometry CategoryTheory
open ATK.HodgeOficial ATK.HodgeGlobalEvaluation20261231
open ATK.HodgeSubmersiveAnalytic20261230

/-- The analytic chart over a genuine nontrivial basic open of a polynomial
affine chart of the actual smooth projective scheme is path connected.
The algebra of sections of that basic open is linked by the certified
localization homeomorphism. -/
theorem schemePolynomialBasicOpen_pathConnected (W : VariedadeProjetivaLisa)
    (U : W.X.Opens) (hU : IsAffineOpen U) (f : Γ(W.X,U)) (hf : f ≠ 0)
    (a : letI := (localBaseMap W U).toAlgebra
      MvPolynomial ι ℂ ≃ₐ[ℂ] Γ(W.X,U)) :
    PathConnectedSpace (Chart W (W.X.basicOpen f)) := by
  letI := (localBaseMap W U).toAlgebra
  letI : PathConnectedSpace (basicOpenPoints f) := polynomialBasicOpen_pathConnected a f hf
  let e := schemeBasicOpenHomeomorph W U hU f
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- A chart can be proved connected from an actual scalar-compatible
localization presentation of its section ring, not a connectivity axiom. -/
structure LocalizedPolynomialPresentation (W : VariedadeProjetivaLisa) (U : W.X.Opens) where
  d : ℕ
  denominator : MvPolynomial (Fin d) ℂ
  denominator_ne_zero : denominator ≠ 0
  polynomialAlgebra : Algebra (MvPolynomial (Fin d) ℂ) Γ(W.X,U)
  scalarTower : letI := (localBaseMap W U).toAlgebra
                letI := polynomialAlgebra
                IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) Γ(W.X,U)
  localization : letI := polynomialAlgebra
                 IsLocalization.Away denominator Γ(W.X,U)

theorem localizedPresentation_pathConnected (W : VariedadeProjetivaLisa) (U : W.X.Opens)
    (P : LocalizedPolynomialPresentation W U) : PathConnectedSpace (Chart W U) := by
  letI := (localBaseMap W U).toAlgebra
  letI := P.polynomialAlgebra
  letI := P.scalarTower
  letI := P.localization
  exact polynomialLocalization_pathConnected P.denominator P.denominator_ne_zero

open ATK.HodgeProjectiveRay20261230 ATK.HodgeComponentIncidence20261231
open ATK.HodgeIrreducibleAnalyticDescent20261231
open ATK.HodgeComponentsZero20261230 ATK.HodgeDegreeZeroClassMap20261230

variable (W : VariedadeProjetivaLisa)
local instance localSectionAlgebra (U : W.X.Opens) : Algebra ℂ Γ(W.X,U) :=
  (localBaseMap W U).toAlgebra

/-- All algebraic points are covered by affine charts whose section rings
have explicit polynomial away-localization presentations. This widens the
prior polynomial atlas sector, retaining actual section algebras. -/
def LocalizedPolynomialAtlas : Prop :=
  ∀ x : W.X, ∃ (U : W.X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U),
    Nonempty (LocalizedPolynomialPresentation W U)

/-- Polynomial atlases occur as the exact denominator-one sector. -/
theorem localizedPolynomialAtlas_of_polynomialAtlas
    (h : ATK.HodgePolynomialAtlas20261231.PolynomialAtlas W) :
    LocalizedPolynomialAtlas W := by
  intro x
  obtain ⟨U,hU,hx,d,⟨a⟩⟩ := h x
  letI := a.toRingHom.toAlgebra
  have ht : IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) Γ(W.X,U) :=
    IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  have hl : IsLocalization.Away (1 : MvPolynomial (Fin d) ℂ) Γ(W.X,U) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one a.bijective
  exact ⟨U,hU,hx,⟨⟨d,1,one_ne_zero, a.toRingHom.toAlgebra, ht, hl⟩⟩⟩

def GoodChart := {U : W.X.Opens // Nonempty (IsAffineOpen U) ∧
  Nonempty (LocalizedPolynomialPresentation W U)}

theorem chartAffine (U : GoodChart W) : IsAffineOpen U.1 := U.2.1.some

theorem goodChart_pathConnected (U : GoodChart W) : PathConnectedSpace (Chart W U.1) :=
  localizedPresentation_pathConnected W U.1 U.2.2.some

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

theorem atlas_cover (h : LocalizedPolynomialAtlas W) (x : W.X) :
    ∃ U : GoodChart W, x ∈ U.1 := by
  obtain ⟨U,hU,hx,ha⟩ := h x
  exact ⟨⟨U,⟨⟨hU⟩,ha⟩⟩,hx⟩

def chartLocus (a : ZerothHomotopy (CanonicalPoint W)) : Set W.X :=
  ⋃ U : {U : GoodChart W // chartLabel W U = a}, (U.1.1 : Set W.X)

theorem chartLocus_open (a : ZerothHomotopy (CanonicalPoint W)) :
    IsOpen (chartLocus W a) :=
  isOpen_iUnion fun U => U.1.1.isOpen

theorem chartLocus_clopen (h : LocalizedPolynomialAtlas W)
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

theorem chartLocus_mem_iff (h : LocalizedPolynomialAtlas W)
    (a : ZerothHomotopy (CanonicalPoint W)) (p : CanonicalPoint W) :
    projectiveAnalytification_toScheme W p ∈ chartLocus W a ↔ ZerothHomotopy.mk p = a := by
  constructor
  · intro hp
    obtain ⟨U,hU⟩ := Set.mem_iUnion.mp hp
    exact (point_label_of_goodChart W U.1 p hU).trans U.2
  · intro hp
    obtain ⟨U,hU⟩ := atlas_cover W h (projectiveAnalytification_toScheme W p)
    exact Set.mem_iUnion.mpr ⟨⟨U,(point_label_of_goodChart W U p hU).symm.trans hp⟩,hU⟩

/-- Global non-splitting on the algebraically specified localized-polynomial-atlas
sector. Does not assume generic-closure analytic connectivity. -/
theorem componentInjective_of_localizedPolynomialAtlas (h : LocalizedPolynomialAtlas W) :
    Function.Injective (toAlgebraicComponent W) := by
  intro a b hab
  obtain ⟨p,rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨q,rfl⟩ := ZerothHomotopy.mk_surjective b
  rw [toAlgebraicComponent_mk,toAlgebraicComponent_mk,ConnectedComponents.coe_eq_coe'] at hab
  have hq := (chartLocus_mem_iff W h (ZerothHomotopy.mk q) q).mpr rfl
  have hp := (chartLocus_clopen W h (ZerothHomotopy.mk q)).connectedComponent_subset hq hab
  exact (chartLocus_mem_iff W h _ p).mp hp

theorem genericLabelConstant_of_localizedPolynomialAtlas (h : LocalizedPolynomialAtlas W) :
    GenericLabelConstant W :=
  genericLabelConstant_of_componentInjective W (componentInjective_of_localizedPolynomialAtlas W h)

/-- Intrinsic cycle class on the canonical H⁰, with the actual generic point
and its uniquely determined geometric component. -/
def atlasCanonicalCycleMap : AlgebraicCycle W.X ℚ →ₗ[ℚ] H2p (canonicalTop W) 0 :=
  degreeZeroCycleMap W (canonicalTop W) (genericAnalyticAssignment W)

theorem atlasCanonicalCycleMap_surjective (h : LocalizedPolynomialAtlas W)
    (a : H2p (canonicalTop W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, atlasCanonicalCycleMap W z = a :=
  degreeZeroCycleMap_surjective_of_genericPoints W _ _
    (genericAssignment_surjective_of_componentInjective W
      (componentInjective_of_localizedPolynomialAtlas W h)) a

theorem official_degree_zero_of_localizedPolynomialAtlas {C : ConstrucoesHodge} (hC : Coerente C)
    (e : CanonicalPoint W ≃ₜ C.an W)
    (h : LocalizedPolynomialAtlas W)
    (hn : ∀ (g : GenericPoint W),
        C.cl W 0 (codimSingletonCycle W g.1 1) =
          componentClass (C.an W)
            (ZerothHomotopy.mk (e (genericSpecializingPoint W g))))
    (a : H2p (C.an W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, C.cl W 0 z = a :=
  official_degree_zero_of_componentIncidence W hC e
    (componentInjective_of_localizedPolynomialAtlas W h) hn a

#print axioms principalOpen_nonempty
#print axioms polynomialBasicOpen_pathConnected
#print axioms polynomialLocalization_pathConnected
#print axioms schemePolynomialBasicOpen_pathConnected
#print axioms LocalizedPolynomialPresentation
#print axioms localizedPresentation_pathConnected
#print axioms LocalizedPolynomialAtlas
#print axioms localizedPolynomialAtlas_of_polynomialAtlas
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
#print axioms componentInjective_of_localizedPolynomialAtlas
#print axioms genericLabelConstant_of_localizedPolynomialAtlas
#print axioms atlasCanonicalCycleMap
#print axioms atlasCanonicalCycleMap_surjective
#print axioms official_degree_zero_of_localizedPolynomialAtlas
end
end ATK.HodgePrincipalLocalization20261231
