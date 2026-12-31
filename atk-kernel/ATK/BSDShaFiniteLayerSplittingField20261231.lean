import ATK.BSDShaPeriodSquareBounds20261231
import ATK.BSDEllipticSelmerUnconditional20261230
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A simultaneous arithmetic producer for every element of an actual
finite Selmer layer, rather than one class at a time. The field is a
compositum of minimum-degree splitting extensions, with an explicit
Selmer-derived upper bound. No uniform bound over n is assumed. -/
namespace ATK.BSDShaFiniteLayerSplittingField
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaMinimumSplittingDegree ATK.BSDShaPeriodSquareBounds
open ATK.BSDEllipticSelmerUnconditional ATK.BSDEllipticSelmerQuotient
open ATK.FiniteTorsionLayers ATK.LigacaoBSD
open scoped BigOperators

/-- Finite composita have a degree no greater than the product of degrees. -/
theorem finrank_finset_sup_le_prod {I : Type} (s : Finset I)
    (F : I → IntermediateField ℚ (AlgebraicClosure ℚ)) :
    Module.finrank ℚ (s.sup F : IntermediateField ℚ (AlgebraicClosure ℚ)) ≤
      ∏ i ∈ s, Module.finrank ℚ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty,Finset.prod_empty,IntermediateField.finrank_bot]
  | @insert x s hx ih =>
    rw [Finset.sup_insert,Finset.prod_insert hx]
    exact (IntermediateField.finrank_sup_le (F x) (s.sup F)).trans (Nat.mul_le_mul_left _ ih)

/-- Construct one finite extension trivializing all classes in the actual
n-torsion Sha layer. Its degree bound is the product of the independently
constructed minimum degrees, not the much larger affine kernel degrees. -/
theorem finite_layer_common_splitting_field (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ L ∧
      Module.finrank ℚ L ≤ (n^2)^(Nat.card (layer (sha E) n)) ∧
      ∀ a : sha E, n • a = 0 → ∃ (f : cociclos E) (Q : PontosBar E ℚ),
        QuotientAddGroup.mk' (cobordos E) f = a.val ∧
        ∀ σ ∈ L.fixingSubgroup,
          (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q-Q := by
  let A := layer (sha E) n
  letI : Finite A := finite_sha_layer E n hn
  letI : Fintype A := Fintype.ofFinite _
  have hchoice (a : A) := minDegree_realized E a.val
  unfold DegreeRealized at hchoice
  choose F f Q hF hdeg hclass hrel using hchoice
  letI (a : A) : FiniteDimensional ℚ (F a) := hF a
  let L := ⨆ a : A, F a
  letI : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_iSup_of_finite
  have hle (a : A) : F a ≤ L := le_iSup F a
  refine ⟨L,inferInstance,?_,?_⟩
  · have hs := finrank_finset_sup_le_prod (Finset.univ : Finset A) F
    rw [Finset.sup_univ_eq_iSup] at hs
    change Module.finrank ℚ L ≤ _ at hs
    have hbound (a : A) : Module.finrank ℚ (F a) ≤ n^2 := by
      rw [hdeg a]
      exact minDegree_le_square E a.val n hn a.property
    calc
      Module.finrank ℚ L ≤ ∏ a : A, Module.finrank ℚ (F a) := hs
      _ ≤ ∏ _a : A, n^2 := Finset.prod_le_prod' fun a _ => hbound a
      _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_eq_nat_card]
  · intro a ha
    let t : A := ⟨a,ha⟩
    refine ⟨f t,Q t,hclass t,?_⟩
    intro σ hσ
    exact hrel t σ (IntermediateField.fixingSubgroup_le (hle t) hσ)

/-- The single-field degree annihilator on a whole original Sha layer,
with the quantitative bound expressed through the native finite Selmer
cardinality, Mordell--Weil rank and exact rational torsion cardinality. -/
theorem finite_layer_common_degree_annihilator (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)), FiniteDimensional ℚ L ∧
      Module.finrank ℚ L ≤ (n^2)^(Nat.card (EllipticSelmer E n) /
        (n^(postoMW E).toNat * Nat.card (layer E.toAffine.Point n))) ∧
      ∀ a : sha E, n • a = 0 → (Module.finrank ℚ L) • a = 0 := by
  obtain ⟨L,hL,hbound,hall⟩ := finite_layer_common_splitting_field E n hn
  rw [sha_layer_cardinality E n hn] at hbound
  refine ⟨L,hL,hbound,?_⟩
  intro a ha
  letI := hL
  obtain ⟨f,Q,hf,hQ⟩ := hall a ha
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (ATK.BSDShaRelativeDegree.sha_order_dvd_splitting_degree E L a f hf Q hQ)

set_option pp.fullNames true
#print axioms finrank_finset_sup_le_prod
#print axioms finite_layer_common_splitting_field
#print axioms finite_layer_common_degree_annihilator
end ATK.BSDShaFiniteLayerSplittingField
