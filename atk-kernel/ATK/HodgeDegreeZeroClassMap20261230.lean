import ATK.HodgeComponentsZero20261230
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory
open ATK.HodgeOficial ATK.HodgeOfficialCycleLinear ATK.HodgeComponentsZero20261230
open scoped BigOperators
namespace ATK.HodgeDegreeZeroClassMap20261230

abbrev GenericPoint (V : VariedadeProjetivaLisa) :=
  {x : V.X // ringKrullDim (V.X.presheaf.stalk x) = 0}

noncomputable def cycleAsFinsupp (V : VariedadeProjetivaLisa) :
    AlgebraicCycle V.X ℚ →ₗ[ℚ] (V.X →₀ ℚ) :=
  { toFun := fun z => Finsupp.onFinset (cycle_support_finite V z).toFinset z
      (by intro x hx; simpa using hx)
    map_add' := by intro z w; ext x; rfl
    map_smul' := by intro a z; ext x; rfl }

theorem cycleAsFinsupp_single (V : VariedadeProjetivaLisa) (x : V.X) (q : ℚ) :
    cycleAsFinsupp V (codimSingletonCycle V x q) = Finsupp.single x q := by
  classical
  ext y
  change codimSingletonCycle V x q y = Finsupp.single x q y
  rw [codimSingletonCycle_apply, Finsupp.single_apply]
  by_cases h : x = y
  · subst y; simp
  · simp [h, Ne.symm h]

noncomputable def pointComponentClass (V : VariedadeProjetivaLisa) (T : TopCat.{0})
    (τ : GenericPoint V → ZerothHomotopy T) (x : V.X) : H2p T 0 := by
  classical
  exact if hx : ringKrullDim (V.X.presheaf.stalk x) = 0 then componentClass T (τ ⟨x,hx⟩) else 0

noncomputable def degreeZeroCycleMap (V : VariedadeProjetivaLisa) (T : TopCat.{0})
    (τ : GenericPoint V → ZerothHomotopy T) : AlgebraicCycle V.X ℚ →ₗ[ℚ] H2p T 0 :=
  (Finsupp.lsum ℚ (fun x =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (pointComponentClass V T τ x))).comp
      (cycleAsFinsupp V)

theorem degreeZeroCycleMap_point (V : VariedadeProjetivaLisa) (T : TopCat.{0})
    (τ : GenericPoint V → ZerothHomotopy T) (x : V.X)
    (hx : ringKrullDim (V.X.presheaf.stalk x) = 0) (q : ℚ) :
    degreeZeroCycleMap V T τ (codimSingletonCycle V x q) = q • componentClass T (τ ⟨x,hx⟩) := by
  classical
  unfold degreeZeroCycleMap
  rw [LinearMap.comp_apply, cycleAsFinsupp_single, Finsupp.lsum_single]
  simp [pointComponentClass,hx]

theorem degreeZeroCycleMap_surjective (V : VariedadeProjetivaLisa) (T : TopCat.{0})
    [Fintype (ZerothHomotopy T)]
    (τ : GenericPoint V → ZerothHomotopy T) (hτ : Function.Surjective τ) (a : H2p T 0) :
    ∃ z ∈ CiclosCodim V.X 0, degreeZeroCycleMap V T τ z = a := by
  classical
  choose x hx using hτ
  let z : AlgebraicCycle V.X ℚ :=
    ∑ i, componentCoordinate T i a • codimSingletonCycle V (x i).1 1
  have hz : z ∈ ciclosCodimSubmodule V.X 0 := by
    unfold z
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (codimSingletonCycle_codim V 0 (x i).1 (x i).2 1)
  have hsum : degreeZeroCycleMap V T τ z = (∑ i, componentCoordinate T i a • componentClass T i) := by
    unfold z
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, degreeZeroCycleMap_point V T τ (x i).1 (x i).2 1, one_smul, hx i]
  exact ⟨z,hz,hsum.trans (components_reconstruct T a)⟩

theorem degreeZeroCycleMap_surjective_on_compact (V : VariedadeProjetivaLisa) (T : TopCat.{0})
    [CompactSpace T] [LocallyPathConnectedSpace T]
    (τ : GenericPoint V → ZerothHomotopy T) (hτ : Function.Surjective τ) (a : H2p T 0) :
    ∃ z ∈ CiclosCodim V.X 0, degreeZeroCycleMap V T τ z = a := by
  classical
  let _ : Fintype (ZerothHomotopy T) := Fintype.ofFinite _
  exact degreeZeroCycleMap_surjective V T τ hτ a

theorem official_class_eq_constructed {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (τ : GenericPoint V → ZerothHomotopy (C.an V))
    (hn : ∀ (x : V.X) (hx : ringKrullDim (V.X.presheaf.stalk x) = 0),
       C.cl V 0 (codimSingletonCycle V x 1) = componentClass (C.an V) (τ ⟨x,hx⟩))
    (z : AlgebraicCycle V.X ℚ) (hz : z ∈ CiclosCodim V.X 0) :
    C.cl V 0 z = degreeZeroCycleMap V (C.an V) τ z := by
  change clLinear hC V 0 z = _
  apply cl_eq_on_codim_of_points V 0 (clLinear hC V 0) (degreeZeroCycleMap V (C.an V) τ) _ z hz
  intro x hx
  change C.cl V 0 (codimSingletonCycle V x 1) = _
  rw [degreeZeroCycleMap_point V (C.an V) τ x hx 1, one_smul]
  exact hn x hx

theorem official_degree_zero_from_components {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) [CompactSpace (C.an V)] [LocallyPathConnectedSpace (C.an V)]
    (τ : GenericPoint V → ZerothHomotopy (C.an V)) (hτ : Function.Surjective τ)
    (hn : ∀ (x : V.X) (hx : ringKrullDim (V.X.presheaf.stalk x) = 0),
       C.cl V 0 (codimSingletonCycle V x 1) = componentClass (C.an V) (τ ⟨x,hx⟩))
    (a : H2p (C.an V) 0) :
    ∃ z ∈ CiclosCodim V.X 0, C.cl V 0 z = a := by
  obtain ⟨z,hz,hcl⟩ := degreeZeroCycleMap_surjective_on_compact V (C.an V) τ hτ a
  exact ⟨z,hz,(official_class_eq_constructed hC V τ hn z hz).trans hcl⟩

noncomputable def genericPointEquivIrreducibleComponents (V : VariedadeProjetivaLisa) :
    GenericPoint V ≃ ↥(irreducibleComponents V.X) :=
  (Equiv.subtypeEquivRight (fun x : V.X => by
    rw [ringKrullDim_stalk_eq_coheight]
    change ((Order.coheight x : ℕ∞) : WithBot ℕ∞) = ↑(0 : ℕ∞) ↔ Order.coheight x = 0
    simp)).trans
    (coheightZeroSetOrderIsoIrreducibleComponents (X := V.X)).toEquiv

theorem genericPoint_nonempty_iff (V : VariedadeProjetivaLisa) :
    Nonempty (GenericPoint V) ↔ Nonempty V.X := by
  constructor
  · rintro ⟨x⟩
    exact ⟨x.1⟩
  · rintro ⟨x⟩
    exact ⟨(genericPointEquivIrreducibleComponents V).symm
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩

noncomputable def connectedAssignment (V : VariedadeProjetivaLisa) (T : TopCat.{0})
    [PathConnectedSpace T] : GenericPoint V → ZerothHomotopy T :=
  fun _ => Classical.arbitrary _

theorem connectedAssignment_surjective (V : VariedadeProjetivaLisa) (T : TopCat.{0})
    [Nonempty V.X] [PathConnectedSpace T] :
    Function.Surjective (connectedAssignment V T) := by
  intro i
  obtain ⟨x⟩ := (genericPoint_nonempty_iff V).mpr inferInstance
  exact ⟨x,Subsingleton.elim _ _⟩

theorem degreeZeroCycleMap_connected_surjective (V : VariedadeProjetivaLisa)
    (T : TopCat.{0}) [Nonempty V.X] [PathConnectedSpace T] (a : H2p T 0) :
    ∃ z ∈ CiclosCodim V.X 0, degreeZeroCycleMap V T (connectedAssignment V T) z = a := by
  classical
  let _ : Fintype (ZerothHomotopy T) := Fintype.ofFinite _
  exact degreeZeroCycleMap_surjective V T (connectedAssignment V T)
    (connectedAssignment_surjective V T) a

theorem genericPoint_finite (V : VariedadeProjetivaLisa) : Finite (GenericPoint V) := by
  let _ : SmoothOfRelativeDimension V.n V.estrutura := V.lisa
  let _ : Smooth V.estrutura := SmoothOfRelativeDimension.smooth V.n V.estrutura
  let _ : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.estrutura
  let _ : CompactSpace V.X := variety_compact V
  let _ : IsNoetherian V.X := ⟨⟩
  have hfin : (irreducibleComponents V.X).Finite := finite_irreducibleComponents_of_isNoetherian
  let _ : Finite ↥(irreducibleComponents V.X) := hfin
  exact Finite.of_injective (genericPointEquivIrreducibleComponents V)
    (genericPointEquivIrreducibleComponents V).injective

theorem degreeZeroCycleMap_surjective_of_genericPoints (V : VariedadeProjetivaLisa) (T : TopCat.{0})
    (τ : GenericPoint V → ZerothHomotopy T) (hτ : Function.Surjective τ) (a : H2p T 0) :
    ∃ z ∈ CiclosCodim V.X 0, degreeZeroCycleMap V T τ z = a := by
  classical
  let _ : Finite (GenericPoint V) := genericPoint_finite V
  let _ : Finite (ZerothHomotopy T) := Finite.of_surjective τ hτ
  let _ : Fintype (ZerothHomotopy T) := Fintype.ofFinite _
  exact degreeZeroCycleMap_surjective V T τ hτ a

theorem official_degree_zero_from_genericPoints {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa)
    (τ : GenericPoint V → ZerothHomotopy (C.an V)) (hτ : Function.Surjective τ)
    (hn : ∀ (x : V.X) (hx : ringKrullDim (V.X.presheaf.stalk x) = 0),
       C.cl V 0 (codimSingletonCycle V x 1) = componentClass (C.an V) (τ ⟨x,hx⟩))
    (a : H2p (C.an V) 0) :
    ∃ z ∈ CiclosCodim V.X 0, C.cl V 0 z = a := by
  obtain ⟨z,hz,hcl⟩ := degreeZeroCycleMap_surjective_of_genericPoints V (C.an V) τ hτ a
  exact ⟨z,hz,(official_class_eq_constructed hC V τ hn z hz).trans hcl⟩
#print axioms cycleAsFinsupp
#print axioms cycleAsFinsupp_single
#print axioms pointComponentClass
#print axioms degreeZeroCycleMap
#print axioms degreeZeroCycleMap_point
#print axioms degreeZeroCycleMap_surjective
#print axioms degreeZeroCycleMap_surjective_on_compact
#print axioms official_class_eq_constructed
#print axioms official_degree_zero_from_components
#print axioms genericPointEquivIrreducibleComponents
#print axioms genericPoint_nonempty_iff
#print axioms connectedAssignment
#print axioms connectedAssignment_surjective
#print axioms degreeZeroCycleMap_connected_surjective
#print axioms genericPoint_finite
#print axioms degreeZeroCycleMap_surjective_of_genericPoints
#print axioms official_degree_zero_from_genericPoints
end ATK.HodgeDegreeZeroClassMap20261230
