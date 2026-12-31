import ATK.HodgeOfficialCycleLinear
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open AlgebraicGeometry ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open scoped BigOperators
namespace ATK.HodgeFinitePointBasis20261231
noncomputable section
set_option linter.all false

variable {C : ConstrucoesHodge} (hC : Coerente C)
variable (W : VariedadeProjetivaLisa) (p : ℕ)

/-- The finite basis is selected exclusively among genuine codimension-p
scheme points. Its rank is the rank of the original cycle-image submodule;
equality with the Hodge rank is not assumed. -/
structure FinitePointBasis where
  count : ℕ
  count_eq_rank : count = Module.finrank ℚ (cycleImage hC W p)
  points : Fin count → W.X
  codim : ∀ i, ringKrullDim (W.X.presheaf.stalk (points i)) = p
  independent : LinearIndependent ℚ (fun i => C.cl W p (codimSingletonCycle W (points i) 1))
  spans : Submodule.span ℚ (Set.range (fun i => C.cl W p (codimSingletonCycle W (points i) 1))) =
    cycleImage hC W p

variable [FiniteDimensional ℚ (ATK.L3Base.hodgeClasses (C.hodge W p))]

theorem finitePointBasis_exists : Nonempty (FinitePointBasis hC W p) := by
  classical
  letI : FiniteDimensional ℚ (cycleImage hC W p) :=
    FiniteDimensional.of_injective (Submodule.inclusion (cycleImage_le_hodgeClasses hC W p))
      (Submodule.inclusion_injective _)
  let S := pointClassSet C W p
  have hS : cycleImage hC W p = Submodule.span ℚ S :=
    cycleImage_eq_pointSpan hC W p
  letI : FiniteDimensional ℚ (Submodule.span ℚ S) := by
    rw [← hS]
    infer_instance
  obtain ⟨f,hf,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  change ∀ i, ∃ x : W.X, ringKrullDim (W.X.presheaf.stalk x) = p ∧
    C.cl W p (codimSingletonCycle W x 1) = f i at hf
  choose x hx hclass using hf
  have hc : (fun i => C.cl W p (codimSingletonCycle W (x i) 1)) = f :=
    funext hclass
  refine ⟨⟨_,congrArg (fun T : Submodule ℚ (H2p (C.an W) p) => Module.finrank ℚ T)
    hS.symm,x,hx,?_,?_⟩⟩
  · rw [hc]
    exact hi
  · rw [hc,hs,←hS]

/-- A rank-selected point basis reconstructs every represented class by a
unique rational coefficient vector, retaining signs and exact support. -/
theorem pointBasis_unique_coordinates (B : FinitePointBasis hC W p)
    (a : H2p (C.an W) p) (ha : a ∈ cycleImage hC W p) :
    ∃! c : Fin B.count → ℚ,
      ∑ i, c i • C.cl W p (codimSingletonCycle W (B.points i) 1) = a := by
  rw [← B.spans] at ha
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp ha
  refine ⟨c,hc,?_⟩
  intro q hq
  have hzero : ∑ i, (q i - c i) • C.cl W p (codimSingletonCycle W (B.points i) 1) = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,hq,hc,sub_self]
  have hh := (Fintype.linearIndependent_iff.mp B.independent) (fun i => q i - c i) hzero
  exact funext (fun i => sub_eq_zero.mp (hh i))

/-- Explicit actual cycle construction from the selected basis; no opaque
existence proof of a general Hodge-cycle witness is inserted. -/
def pointBasisCycle (B : FinitePointBasis hC W p) (c : Fin B.count → ℚ) :
    AlgebraicCycle W.X ℚ :=
  ∑ i, c i • codimSingletonCycle W (B.points i) 1

theorem pointBasisCycle_codim (B : FinitePointBasis hC W p) (c : Fin B.count → ℚ) :
    pointBasisCycle hC W p B c ∈ CiclosCodim W.X p := by
  change pointBasisCycle hC W p B c ∈ ciclosCodimSubmodule W.X p
  unfold pointBasisCycle
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (codimSingletonCycle_codim W p (B.points i) (B.codim i) 1)

theorem pointBasisCycle_class (B : FinitePointBasis hC W p) (c : Fin B.count → ℚ) :
    C.cl W p (pointBasisCycle hC W p B c) =
      ∑ i, c i • C.cl W p (codimSingletonCycle W (B.points i) 1) := by
  change clLinear hC W p (pointBasisCycle hC W p B c) = _
  unfold pointBasisCycle
  simp only [map_sum,map_smul] <;> rfl

theorem pointBasisCycle_surjective_image (B : FinitePointBasis hC W p)
    (a : H2p (C.an W) p) (ha : a ∈ cycleImage hC W p) :
    ∃ c, pointBasisCycle hC W p B c ∈ CiclosCodim W.X p ∧
      C.cl W p (pointBasisCycle hC W p B c) = a := by
  obtain ⟨c,hc,_⟩ := pointBasis_unique_coordinates hC W p B a ha
  exact ⟨c,pointBasisCycle_codim hC W p B c,(pointBasisCycle_class hC W p B c).trans hc⟩

/-- The number of selected points is minimal among all finite point
families spanning the actual algebraic sector. -/
theorem pointBasis_count_minimal (B : FinitePointBasis hC W p)
    {ι : Type*} [Fintype ι] (x : ι → W.X)
    (hspan : Submodule.span ℚ (Set.range (fun i => C.cl W p (codimSingletonCycle W (x i) 1))) =
      cycleImage hC W p) :
    B.count ≤ Fintype.card ι := by
  rw [B.count_eq_rank,←hspan]
  exact finrank_range_le_card (R := ℚ) (fun i => C.cl W p (codimSingletonCycle W (x i) 1))

theorem algebraic_rank_le_hodge_rank :
    Module.finrank ℚ (cycleImage hC W p) ≤
      Module.finrank ℚ (ATK.L3Base.hodgeClasses (C.hodge W p)) :=
  Submodule.finrank_mono (cycleImage_le_hodgeClasses hC W p)

/-- The exact original native consumer follows once the independently
measured Hodge rank reaches the actual algebraic rank. The remaining rank
equality is NOT derived simply from existence of the finite basis. -/
theorem hodge_from_rank_equality
    (hr : Module.finrank ℚ (cycleImage hC W p) =
      Module.finrank ℚ (ATK.L3Base.hodgeClasses (C.hodge W p)))
    (a : H2p (C.an W) p) (ha : ATK.L3Base.IsHodgeClass (C.hodge W p) a) :
    (modelo C).IsAlgebraic (X := W) (p := p) a := by
  have he := Submodule.eq_of_le_of_finrank_eq (cycleImage_le_hodgeClasses hC W p) hr
  have hmem : a ∈ cycleImage hC W p := by
    rw [he]
    exact ha
  obtain ⟨B⟩ := finitePointBasis_exists hC W p
  obtain ⟨c,hc,hca⟩ := pointBasisCycle_surjective_image hC W p B a hmem
  exact ⟨_,hc,hca⟩

/-- A STRICT independently proved rank gap produces an actual obstruction
in the original native cohomology space, rather than a synthetic model.
This does not prove that such a gap occurs in faithful classical geometry. -/
theorem strict_rank_gap_native_obstruction
    (hr : Module.finrank ℚ (cycleImage hC W p) <
      Module.finrank ℚ (ATK.L3Base.hodgeClasses (C.hodge W p))) :
    ∃ a : H2p (C.an W) p, ATK.L3Base.IsHodgeClass (C.hodge W p) a ∧
      ¬ (modelo C).IsAlgebraic (X := W) (p := p) a := by
  by_contra! h
  have hle : ATK.L3Base.hodgeClasses (C.hodge W p) ≤ cycleImage hC W p := by
    intro a ha
    exact (algebraic_iff_mem_cycleImage hC W p a).mp (h a ha)
  have he := le_antisymm (cycleImage_le_hodgeClasses hC W p) hle
  rw [he] at hr
  exact (lt_irrefl _ hr)

/-- The genuine residual among Hodge classes, excluding non-Hodge
cohomology directions. -/
def algebraicInsideHodge :
    Submodule ℚ (ATK.L3Base.hodgeClasses (C.hodge W p)) :=
  (cycleImage hC W p).comap (ATK.L3Base.hodgeClasses (C.hodge W p)).subtype

abbrev NativeHodgeDefect :=
  (ATK.L3Base.hodgeClasses (C.hodge W p)) ⧸ algebraicInsideHodge hC W p

theorem nativeHodgeDefect_rank_add :
    Module.finrank ℚ (NativeHodgeDefect hC W p) +
      Module.finrank ℚ (cycleImage hC W p) =
      Module.finrank ℚ (ATK.L3Base.hodgeClasses (C.hodge W p)) := by
  have h := (algebraicInsideHodge hC W p).finrank_quotient_add_finrank
  have he : Module.finrank ℚ (algebraicInsideHodge hC W p) =
      Module.finrank ℚ (cycleImage hC W p) :=
    (Submodule.comapSubtypeEquivOfLe (cycleImage_le_hodgeClasses hC W p)).finrank_eq
  rw [he] at h
  exact h

theorem nativeHodgeDefect_rank_exact :
    Module.finrank ℚ (NativeHodgeDefect hC W p) =
      Module.finrank ℚ (ATK.L3Base.hodgeClasses (C.hodge W p)) -
        Module.finrank ℚ (cycleImage hC W p) := by
  have h := nativeHodgeDefect_rank_add hC W p
  omega

theorem nativeHodgeDefect_zero_iff
    (a : ATK.L3Base.hodgeClasses (C.hodge W p)) :
    (Submodule.Quotient.mk a : NativeHodgeDefect hC W p) = 0 ↔
      (modelo C).IsAlgebraic (X := W) (p := p) a.1 := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact (algebraic_iff_mem_cycleImage hC W p a.1).symm

#print axioms algebraicInsideHodge
#print axioms nativeHodgeDefect_rank_add
#print axioms nativeHodgeDefect_rank_exact
#print axioms nativeHodgeDefect_zero_iff
#print axioms strict_rank_gap_native_obstruction
#print axioms FinitePointBasis
#print axioms finitePointBasis_exists
#print axioms pointBasis_unique_coordinates
#print axioms pointBasisCycle
#print axioms pointBasisCycle_codim
#print axioms pointBasisCycle_class
#print axioms pointBasisCycle_surjective_image
#print axioms pointBasis_count_minimal
#print axioms algebraic_rank_le_hodge_rank
#print axioms hodge_from_rank_equality
end
end ATK.HodgeFinitePointBasis20261231
