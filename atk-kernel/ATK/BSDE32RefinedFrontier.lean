import ATK.BSDE32CompletionBridge
import Mathlib.GroupTheory.OrderOfElement

namespace ATK.BSDE32RefinedFrontier

open WeierstrassCurve IsDedekindDomain HeightOneSpectrum IsDiscreteValuationRing NumberField
open ATK.BSDInvariantes ATK.BSDRefinada ATK.BSDE32OddReduction ATK.L4Base

theorem minimal_of_unit_discriminant
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (h : valuation K (maximalIdeal R) W.Δ = 1) : IsMinimal R W := by
  refine ⟨⟨by simpa only [one_smul] using (inferInstance : IsIntegral R W), ?_⟩⟩
  intro C _ _
  change (valuation_Δ_aux R (C • W)).val ≤ (valuation_Δ_aux R ((1 : VariableChange K) • W)).val
  rw [one_smul, valuation_Δ_aux_eq_of_isIntegral R W, h]
  exact (valuation_Δ_aux R (C • W)).property

theorem minimal_E32_at_odd_place (v : HeightOneSpectrum (𝓞 ℚ))
    (h : (2 : 𝓞 ℚ) ∉ v.asIdeal) :
    (E32.baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ) := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W := E32.baseChange K
  let W₀ : WeierstrassCurve R := ⟨0,0,0,-1,0⟩
  have hW : W₀.baseChange K = W := by
    ext <;> simp [W₀, W, E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  let _ : IsIntegral R W := ⟨⟨W₀,hW.symm⟩⟩
  apply minimal_of_unit_discriminant R K W
  have h₂ : IsUnit (2 : R) := by
    apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    have e : (2 : R) = algebraMap (𝓞 ℚ) R 2 := (map_ofNat (algebraMap (𝓞 ℚ) R) 2).symm
    rw [e, algebraMap_adicCompletionIntegers_apply, adicCompletion.valued_coe]
    exact v.valuation_eq_one_iff_notMem.mpr h
  have hΔ : W₀.Δ = (2 : R)^6 := by
    norm_num [W₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [← hW, WeierstrassCurve.baseChange, map_Δ, valuation_eq_one_iff_notMem, hΔ]
  intro hn
  exact ((IsLocalRing.mem_maximalIdeal _).mp hn) (h₂.pow _)

theorem globally_minimal_E32 : MinimalGlobal E32 := by
  intro v
  by_cases h : (2 : 𝓞 ℚ) ∈ v.asIdeal
  · rw [eq_placeTwo_of_two_mem h]
    exact ATK.BSDE32CompletionBridge.minimal_in_number_field_completion
  · exact minimal_E32_at_odd_place v h

theorem E32_periodo_uses_minimal_model :
    ∃ C : VariableChange ℚ, MinimalGlobal (C • E32) ∧
      periodo E32 = periodoModelo (C • E32) := by
  have hb : ∃ C : VariableChange ℚ, MinimalGlobal (C • E32) :=
    ⟨1, by simpa only [one_smul] using globally_minimal_E32⟩
  exact ⟨_, hb.choose_spec, dite_eq_left hb⟩

theorem refined_E32_exact_remaining :
    FormulaRefinada E32 ↔ Finite (sha E32) ∧ ∃ Lc : LFunctionContinued E32,
      coefLider Lc = ((periodo E32 * Nat.card (sha E32) / 8 : ℝ) : ℂ) := by
  apply ATK.BSDE32TamagawaCosets.refined_E32_iff_of_factor_two
  rw [← tamagawa_E32_eq_factor_two]
  exact ATK.BSDE32CompletionBridge.tamagawa_E32

/-- A torsion group is trivial if it has no nonzero points killed by a prime. -/
theorem subsingleton_of_no_prime_torsion {A : Type*} [AddCommGroup A]
    (torsion : ∀ a : A, IsOfFinAddOrder a)
    (noPrime : ∀ p : ℕ, p.Prime → ∀ a : A, p • a = 0 → a = 0) :
    Subsingleton A := by
  have hzero (a : A) : a = 0 := by
    by_contra hnonzero
    let n := addOrderOf a
    have hpos : 0 < n := (torsion a).addOrderOf_pos
    have hn : n ≠ 1 := fun h => hnonzero (AddMonoid.addOrderOf_eq_one_iff.mp h)
    obtain ⟨p,hprime,hdvd⟩ := Nat.exists_prime_and_dvd hn
    have ha : p • ((n / p) • a) = 0 := by
      rw [← mul_smul, Nat.mul_div_cancel' hdvd]
      exact addOrderOf_nsmul_eq_zero a
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (noPrime p hprime _ ha)
    exact (not_le_of_gt (Nat.div_lt_self hpos hprime.one_lt)) (Nat.le_of_dvd
      (Nat.div_pos (Nat.le_of_dvd hpos hdvd) hprime.pos) hd)
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

theorem E32_refined_of_trivialSha_and_central_value
    (hSha : Subsingleton (sha E32)) (Lc : LFunctionContinued E32)
    (hL : Lc.L 1 ≠ 0) (hValue : Lc.L 1 = ((periodo E32 / 8 : ℝ) : ℂ)) :
    FormulaRefinada E32 := by
  have _ : Finite (sha E32) := Finite.of_subsingleton
  apply refined_E32_exact_remaining.mpr
  refine ⟨inferInstance, Lc, ?_⟩
  rw [coefLider_of_ne_zero Lc hL, Nat.card_eq_one_iff_unique.mpr ?_]
  · simpa using hValue
  · exact ⟨hSha, ⟨0⟩⟩

end ATK.BSDE32RefinedFrontier

#print axioms ATK.BSDE32RefinedFrontier.minimal_of_unit_discriminant
#print axioms ATK.BSDE32RefinedFrontier.minimal_E32_at_odd_place
#print axioms ATK.BSDE32RefinedFrontier.globally_minimal_E32
#print axioms ATK.BSDE32RefinedFrontier.E32_periodo_uses_minimal_model
#print axioms ATK.BSDE32RefinedFrontier.refined_E32_exact_remaining
#print axioms ATK.BSDE32RefinedFrontier.subsingleton_of_no_prime_torsion
#print axioms ATK.BSDE32RefinedFrontier.E32_refined_of_trivialSha_and_central_value
