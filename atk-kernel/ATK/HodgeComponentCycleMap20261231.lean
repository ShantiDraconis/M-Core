import ATK.HodgeComponentIncidence20261231

open AlgebraicGeometry CategoryTheory Topology
open ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open ATK.HodgeComponentsZero20261230 ATK.HodgeDegreeZeroClassMap20261230
open ATK.HodgeGlobalEvaluation20261231 ATK.HodgeComponentIncidence20261231
open scoped BigOperators
namespace ATK.HodgeComponentCycleMap20261231
noncomputable section

variable (W : VariedadeProjetivaLisa)
local instance : DecidableEq (ConnectedComponents W.X) := Classical.decEq _

/-- Component class on the actual analytic points, pulled back from the
characteristic function of an algebraic connected component. No chosen
analytic path or splitting of its fiber is used. -/
def algebraicComponentClass (c : ConnectedComponents W.X) :
    H2p (canonicalTop W) 0 := by
  classical
  exact algebraicH0Pullback W (fun d => if d = c then 1 else 0)

theorem algebraicComponentClass_coordinate (c : ConnectedComponents W.X)
    (i : ZerothHomotopy (CanonicalPoint W)) :
    componentCoordinate (canonicalTop W) i (algebraicComponentClass W c) =
      if toAlgebraicComponent W i = c then 1 else 0 := by
  classical
  exact algebraicH0Pullback_coordinate W _ i

/-- The actual generic point determines the algebraic component that the
codimension-zero cycle labels. For nongeneric points this degree-zero map
is zero. -/
def algebraicPointClass (x : W.X) : H2p (canonicalTop W) 0 := by
  classical
  exact if ringKrullDim (W.X.presheaf.stalk x) = 0 then
    algebraicComponentClass W (ConnectedComponents.mk x) else 0

/-- Construct the algebraic-component normalization candidate from a genuine
rational cycle using its actual finite support in the scheme's generic points.
Identification with the geometric cycle class still requires analytic
non-splitting and the geometry of the smooth components. -/
def algebraicComponentCycleMap : AlgebraicCycle W.X ℚ →ₗ[ℚ] H2p (canonicalTop W) 0 :=
  (Finsupp.lsum ℚ (fun x =>
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (algebraicPointClass W x))).comp
      (cycleAsFinsupp W)

theorem algebraicComponentCycleMap_point (x : W.X)
    (hx : ringKrullDim (W.X.presheaf.stalk x) = 0) (q : ℚ) :
    algebraicComponentCycleMap W (codimSingletonCycle W x q) =
      q • algebraicComponentClass W (ConnectedComponents.mk x) := by
  classical
  unfold algebraicComponentCycleMap
  rw [LinearMap.comp_apply, cycleAsFinsupp_single, Finsupp.lsum_single]
  simp [algebraicPointClass,hx]

/-- Each explicitly normalized algebraic component indicator is represented
by an original, genuine scheme cycle, without assuming analytic non-splitting. -/
theorem algebraicComponentClass_realized (c : ConnectedComponents W.X) :
    ∃ z ∈ CiclosCodim W.X 0,
      algebraicComponentCycleMap W z = algebraicComponentClass W c := by
  obtain ⟨g,hg⟩ := genericAlgebraicComponent_surjective W c
  refine ⟨codimSingletonCycle W g.1 1,codimSingletonCycle_codim W 0 g.1 g.2 1,?_⟩
  rw [algebraicComponentCycleMap_point W g.1 g.2,one_smul]
  exact congrArg (algebraicComponentClass W) hg

/-- Every rational algebraic-component function has an actual cycle preimage,
independently of whether an algebraic component splits analytically. -/
theorem algebraicH0Pullback_realized (f : ConnectedComponents W.X → ℚ) :
    ∃ z ∈ CiclosCodim W.X 0,
      algebraicComponentCycleMap W z = algebraicH0Pullback W f := by
  classical
  letI := algebraicConnectedComponents_finite W
  letI : Fintype (ConnectedComponents W.X) := Fintype.ofFinite _
  choose z hz he using algebraicComponentClass_realized W
  let s : AlgebraicCycle W.X ℚ := ∑ c, f c • z c
  refine ⟨s,?_,?_⟩
  · change s ∈ ciclosCodimSubmodule W.X 0
    unfold s
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hz c)
  · apply componentCoordinates_injective (canonicalTop W)
    intro i
    unfold s
    rw [map_sum,map_sum,algebraicH0Pullback_coordinate]
    simp_rw [map_smul,he,algebraicComponentClass_coordinate]
    simp

/-- Exact coefficient formula: the rational cycle is not truncated or
replaced by a scalar; each analytic coordinate is a finite sum over the
original support, using the actual algebraic component incidence. -/
theorem algebraicComponentCycleMap_coordinate
    (z : AlgebraicCycle W.X ℚ) (hz : z ∈ CiclosCodim W.X 0)
    (i : ZerothHomotopy (CanonicalPoint W)) :
    componentCoordinate (canonicalTop W) i (algebraicComponentCycleMap W z) =
      ∑ x ∈ (cycle_support_finite W z).toFinset,
        z x * (if toAlgebraicComponent W i = ConnectedComponents.mk x then 1 else 0) := by
  classical
  conv_lhs => rw [cycle_expansion W z]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x ∈ z.support := by simpa using hx
  rw [map_smul,algebraicComponentCycleMap_point W x (hz x hx') 1,one_smul,
    map_smul,algebraicComponentClass_coordinate,smul_eq_mul]

/-- Any normalized degree-zero cycle has the same coordinate at every
analytic component lying above the same algebraic connected component.
This is an exact residual obstruction, computed from the existing scheme
rather than from an arbitrary analytic model. -/
theorem algebraicComponentCycleMap_coordinate_constant
    (z : AlgebraicCycle W.X ℚ) (hz : z ∈ CiclosCodim W.X 0)
    (i j : ZerothHomotopy (CanonicalPoint W))
    (h : toAlgebraicComponent W i = toAlgebraicComponent W j) :
    componentCoordinate (canonicalTop W) i (algebraicComponentCycleMap W z) =
      componentCoordinate (canonicalTop W) j (algebraicComponentCycleMap W z) := by
  rw [algebraicComponentCycleMap_coordinate W z hz i,
    algebraicComponentCycleMap_coordinate W z hz j,h]

/-- If a genuine algebraic connected component splits into distinct
analytic path components, its unmatched analytic class cannot be in this
normalized cycle image. This refutes this specific route when its precise
geometric obstruction is present; it does not refute Hodge. -/
theorem split_component_delta_not_realized
    (i j : ZerothHomotopy (CanonicalPoint W)) (hne : i ≠ j)
    (h : toAlgebraicComponent W i = toAlgebraicComponent W j) :
    ¬ ∃ z ∈ CiclosCodim W.X 0,
      algebraicComponentCycleMap W z = componentClass (canonicalTop W) i := by
  rintro ⟨z,hz,he⟩
  have hh := algebraicComponentCycleMap_coordinate_constant W z hz i j h
  rw [he,componentCoordinate_self,componentCoordinate_other _ _ _ hne] at hh
  exact one_ne_zero hh

/-- Full ordinary H^0 is reached as soon as the one genuine unresolved
non-splitting theorem is available. The normalized map above is fixed
independently rather than a parameter chosen to make this theorem true. -/
theorem algebraicComponentCycleMap_surjective
    (hi : Function.Injective (toAlgebraicComponent W))
    (a : H2p (canonicalTop W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, algebraicComponentCycleMap W z = a := by
  obtain ⟨f,hf⟩ := (algebraicH0Pullback_surjective_iff_componentInjective W).mpr hi a
  obtain ⟨z,hz,he⟩ := algebraicH0Pullback_realized W f
  exact ⟨z,hz,he.trans hf⟩

/-- In the non-splitting sector this fixed normalization agrees on all
codimension-zero cycles with the existing original generic-point class map.
The statement certifies a correspondence, not an assumption of fidelity. -/
theorem algebraicComponentCycleMap_eq_degreeZero
    (hi : Function.Injective (toAlgebraicComponent W))
    (z : AlgebraicCycle W.X ℚ) (hz : z ∈ CiclosCodim W.X 0) :
    algebraicComponentCycleMap W z =
      degreeZeroCycleMap W (canonicalTop W) (genericAnalyticAssignment W) z := by
  classical
  apply cl_eq_on_codim_of_points W 0 _ _ _ z hz
  intro x hx
  rw [algebraicComponentCycleMap_point W x hx,degreeZeroCycleMap_point W _ _ x hx,one_smul,one_smul]
  apply componentCoordinates_injective (canonicalTop W)
  intro i
  rw [algebraicComponentClass_coordinate]
  by_cases h : i = genericAnalyticAssignment W ⟨x,hx⟩
  · subst i
    rw [genericAssignment_commutes,genericAlgebraicComponent,if_pos rfl,componentCoordinate_self]
  · rw [componentCoordinate_other _ _ _ (Ne.symm h)]
    rw [if_neg]
    intro he
    apply h
    apply hi
    simpa [genericAssignment_commutes,genericAlgebraicComponent] using he

#print axioms algebraicComponentClass_coordinate
#print axioms algebraicComponentCycleMap_point
#print axioms algebraicComponentClass_realized
#print axioms algebraicH0Pullback_realized
#print axioms algebraicComponentCycleMap_coordinate
#print axioms algebraicComponentCycleMap_coordinate_constant
#print axioms split_component_delta_not_realized
#print axioms algebraicComponentCycleMap_surjective
#print axioms algebraicComponentCycleMap_eq_degreeZero
end
end ATK.HodgeComponentCycleMap20261231
