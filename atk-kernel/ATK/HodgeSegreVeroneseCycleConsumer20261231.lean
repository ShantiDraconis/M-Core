import ATK.HodgeSegreVeronese20261231

open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
open ATK.HodgeSegreVeronese20261231
open ATK.HodgeComponentsZero20261230 ATK.HodgeDegreeZeroClassMap20261230
open ATK.HodgeComponentsZeroResidual20261230 ATK.HodgeOfficialCycleLinear
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ATK.HodgeSegreVeroneseCycleConsumer20261231
noncomputable section
set_option linter.all false

variable {N d : ℕ} {I : Type} [Fintype I] [Nonempty I]
variable (e : Fin (N+1) ≃ I × Fin (d+1)) (hd : 0 < d)
variable (W : VariedadeProjetivaLisa) (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i]
variable (himage : Set.range i = ProjectiveSpectrum.zeroLocus
  (homogeneousSubmodule (Fin (N+1)) ℂ) (segreVeroneseIdeal e))

include e hd i himage in
theorem embedded_segreVeronese_scheme_nonempty : Nonempty W.X := by
  letI : PathConnectedSpace (Zeros (embeddingIdeal W N i).toIdeal) :=
    embedded_segreVeronese_pathConnected e hd W i himage
  obtain ⟨p⟩ := (show Nonempty (Zeros (embeddingIdeal W N i).toIdeal) from inferInstance)
  exact ⟨((embeddedAnalytificationEquiv W N i) p).1⟩

/-- An actual generic-point assignment obtained from the established
connected original embedding, without an external cycle nonzero premise. -/
def embeddedSegreVeroneseAssignment :
    GenericPoint W → ZerothHomotopy (XC (embeddingIdeal W N i).toIdeal) := by
  letI : PathConnectedSpace (XC (embeddingIdeal W N i).toIdeal) :=
    embedded_segreVeronese_pathConnected e hd W i himage
  exact connectedAssignment W _

theorem embeddedSegreVeroneseAssignment_surjective :
    Function.Surjective (embeddedSegreVeroneseAssignment e hd W i himage) := by
  letI : PathConnectedSpace (XC (embeddingIdeal W N i).toIdeal) :=
    embedded_segreVeronese_pathConnected e hd W i himage
  letI : Nonempty W.X := embedded_segreVeronese_scheme_nonempty e hd W i himage
  exact connectedAssignment_surjective W _

/-- Concrete rational degree-zero cycle-class realization for every class
in the native singular H^0 of the actual Segre-Veronese embedding. This is the
normalized native generic-point map, not a claim about an unidentified
ConstrucoesHodge.cl. -/
theorem embeddedSegreVeronese_normalized_degreeZero
    (a : H2p (XC (embeddingIdeal W N i).toIdeal) 0) :
    ∃ z ∈ CiclosCodim W.X 0,
      degreeZeroCycleMap W _ (embeddedSegreVeroneseAssignment e hd W i himage) z = a :=
  degreeZeroCycleMap_surjective_of_genericPoints W _ _
    (embeddedSegreVeroneseAssignment_surjective e hd W i himage) a

include e hd himage in
/-- Exact original consumer retains its genuine cycle-map normalization
obligation. No separate analytic path-connectedness premise remains. -/
theorem official_embeddedSegreVeronese_degreeZero {C : ConstrucoesHodge}
    (hC : Coerente C) (hX : C.an W = XC (embeddingIdeal W N i).toIdeal)
    (x : W.X) (hx : ringKrullDim (W.X.presheaf.stalk x) = 0)
    (hcl : C.cl W 0 (codimSingletonCycle W x 1) ≠ 0) (a : H2p (C.an W) 0) :
    (modelo C).IsAlgebraic (X := W) (p := 0) a := by
  classical
  change ∃ z ∈ CiclosCodim W.X 0, C.cl W 0 z = a
  letI : PathConnectedSpace (C.an W) := by
    rw [hX]
    exact embedded_segreVeronese_pathConnected e hd W i himage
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

#print axioms embedded_segreVeronese_scheme_nonempty
#print axioms embeddedSegreVeroneseAssignment
#print axioms embeddedSegreVeroneseAssignment_surjective
#print axioms embeddedSegreVeronese_normalized_degreeZero
#print axioms official_embeddedSegreVeronese_degreeZero
end
end ATK.HodgeSegreVeroneseCycleConsumer20261231
