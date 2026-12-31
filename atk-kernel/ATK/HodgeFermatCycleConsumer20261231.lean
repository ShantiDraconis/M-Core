import ATK.HodgeFermatProjective20261231

open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
open ATK.HodgeFermatProjective20261231
open ATK.HodgeComponentsZero20261230 ATK.HodgeDegreeZeroClassMap20261230
open ATK.HodgeComponentsZeroResidual20261230 ATK.HodgeOfficialCycleLinear
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ATK.HodgeFermatCycleConsumer20261231
noncomputable section
set_option linter.all false

variable {N : ℕ} (d : ℕ) (hN : 2 ≤ N) (hd : 0 < d)
variable (W : VariedadeProjetivaLisa) (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i]
variable (himage : Set.range i = ProjectiveSpectrum.zeroLocus
  (homogeneousSubmodule (Fin (N+1)) ℂ) (fermatIdeal (N := N) d))

include d hN hd i himage in
theorem embedded_fermat_scheme_nonempty : Nonempty W.X := by
  letI : PathConnectedSpace (Zeros (embeddingIdeal W N i).toIdeal) :=
    embedded_fermat_pathConnected d hN hd W i himage
  obtain ⟨p⟩ := (show Nonempty (Zeros (embeddingIdeal W N i).toIdeal) from inferInstance)
  exact ⟨((embeddedAnalytificationEquiv W N i) p).1⟩

/-- An actual generic-point assignment obtained from the established
connected original embedding, without an external cycle nonzero premise. -/
def embeddedFermatAssignment :
    GenericPoint W → ZerothHomotopy (XC (embeddingIdeal W N i).toIdeal) := by
  letI : PathConnectedSpace (XC (embeddingIdeal W N i).toIdeal) :=
    embedded_fermat_pathConnected d hN hd W i himage
  exact connectedAssignment W _

theorem embeddedFermatAssignment_surjective :
    Function.Surjective (embeddedFermatAssignment d hN hd W i himage) := by
  letI : PathConnectedSpace (XC (embeddingIdeal W N i).toIdeal) :=
    embedded_fermat_pathConnected d hN hd W i himage
  letI : Nonempty W.X := embedded_fermat_scheme_nonempty d hN hd W i himage
  exact connectedAssignment_surjective W _

/-- Concrete rational degree-zero cycle-class realization for every class
in the native singular H^0 of the actual Fermat embedding. This is the
normalized native generic-point map, not a claim about an unidentified
ConstrucoesHodge.cl. -/
theorem embeddedFermat_normalized_degreeZero
    (a : H2p (XC (embeddingIdeal W N i).toIdeal) 0) :
    ∃ z ∈ CiclosCodim W.X 0,
      degreeZeroCycleMap W _ (embeddedFermatAssignment d hN hd W i himage) z = a :=
  degreeZeroCycleMap_surjective_of_genericPoints W _ _
    (embeddedFermatAssignment_surjective d hN hd W i himage) a

include d hN hd himage in
/-- Exact original consumer retains its genuine cycle-map normalization
obligation. No separate analytic path-connectedness premise remains. -/
theorem official_embeddedFermat_degreeZero {C : ConstrucoesHodge}
    (hC : Coerente C) (hX : C.an W = XC (embeddingIdeal W N i).toIdeal)
    (x : W.X) (hx : ringKrullDim (W.X.presheaf.stalk x) = 0)
    (hcl : C.cl W 0 (codimSingletonCycle W x 1) ≠ 0) (a : H2p (C.an W) 0) :
    (modelo C).IsAlgebraic (X := W) (p := 0) a := by
  classical
  change ∃ z ∈ CiclosCodim W.X 0, C.cl W 0 z = a
  letI : PathConnectedSpace (C.an W) := by
    rw [hX]
    exact embedded_fermat_pathConnected d hN hd W i himage
  letI : Fintype (ZerothHomotopy (C.an W)) := Fintype.ofFinite _
  apply degree_zero_from_component_points hC W _ a
  intro k
  refine ⟨x,hx,?_,?_⟩
  · intro hq
    apply hcl
    apply componentCoordinates_injective (C.an W)
    intro l
    rw [Subsingleton.elim l k,hq,map_zero]
  · intro l hl
    exact (hl (Subsingleton.elim l k)).elim

#print axioms embedded_fermat_scheme_nonempty
#print axioms embeddedFermatAssignment
#print axioms embeddedFermatAssignment_surjective
#print axioms embeddedFermat_normalized_degreeZero
#print axioms official_embeddedFermat_degreeZero
end
end ATK.HodgeFermatCycleConsumer20261231
