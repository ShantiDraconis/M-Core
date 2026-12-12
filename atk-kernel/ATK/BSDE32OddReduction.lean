import ATK.BSDRefinada
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

namespace ATK.BSDE32OddReduction
open WeierstrassCurve IsDedekindDomain HeightOneSpectrum IsDiscreteValuationRing NumberField

theorem minimal_good_of_discriminant_unit
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (h : valuation K (maximalIdeal R) W.Δ = 1) :
    (W.minimal R).HasGoodReduction R := by
  let V := W.minimal R
  let C := (W.exists_isMinimal R).choose
  have hC : C⁻¹ • V = W := by
    change C⁻¹ • (C • W) = W
    rw [inv_smul_smul]
  have hi : IsIntegral R (C⁻¹ • V) := hC.symm ▸ inferInstanceAs (IsIntegral R W)
  have hv : (valuation_Δ_aux R (C⁻¹ • V)).val = 1 := by
    rw [hC, valuation_Δ_aux_eq_of_isIntegral, h]
  have ha : valuation_Δ_aux R ((1 : VariableChange K) • V) ≤
      valuation_Δ_aux R (C⁻¹ • V) := by
    change (valuation_Δ_aux R ((1 : VariableChange K) • V)).val ≤
      (valuation_Δ_aux R (C⁻¹ • V)).val
    rw [hv]
    exact (valuation_Δ_aux R ((1 : VariableChange K) • V)).property
  have hb := (IsMinimal.val_Δ_maximal (R := R) (W := V)).2 hi ha
  change (valuation_Δ_aux R (C⁻¹ • V)).val ≤
    (valuation_Δ_aux R ((1 : VariableChange K) • V)).val at hb
  rw [hv, one_smul] at hb
  have he := le_antisymm (valuation_Δ_aux R V).property hb
  exact ⟨by rw [← valuation_Δ_aux_eq_of_isIntegral R V]; exact he⟩

private def integralE (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 0, -1, 0⟩

theorem integralE_discriminant (R : Type*) [CommRing R] : (integralE R).Δ = 64 := by
  norm_num [integralE, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem good_at_primes_away_from_two
    (v : HeightOneSpectrum (𝓞 ℚ)) (h : (2 : 𝓞 ℚ) ∉ v.asIdeal) :
    ((ATK.L4Base.E32.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W := ATK.L4Base.E32.baseChange K
  have hm : (integralE R).baseChange K = W := by
    ext <;> simp [integralE, W, ATK.L4Base.E32, ATK.CongruentCurve.E,
      WeierstrassCurve.baseChange]
  let _ : IsIntegral R W := ⟨⟨integralE R, hm.symm⟩⟩
  apply minimal_good_of_discriminant_unit R K W
  have h2 : IsUnit (2 : R) := by
    apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    have eq : (2 : R) = algebraMap (𝓞 ℚ) R 2 := (map_ofNat (algebraMap (𝓞 ℚ) R) 2).symm
    rw [eq, algebraMap_adicCompletionIntegers_apply, adicCompletion.valued_coe]
    exact v.valuation_eq_one_iff_notMem.mpr h
  have hu : IsUnit ((integralE R).Δ) := by
    rw [integralE_discriminant]
    convert h2.pow 6 using 1
    norm_num
  rw [← hm, WeierstrassCurve.baseChange, map_Δ, valuation_eq_one_iff_notMem]
  intro hn
  exact ((IsLocalRing.mem_maximalIdeal _).mp hn) hu

theorem tamagawa_factor_one_away_from_two
    (v : HeightOneSpectrum (𝓞 ℚ)) (h : (2 : 𝓞 ℚ) ∉ v.asIdeal) :
    ATK.BSDRefinada.fatorTamagawa ATK.L4Base.E32 v = 1 :=
  ATK.BSDRefinada.fatorTamagawa_of_good _ _ (good_at_primes_away_from_two v h)

noncomputable def placeTwo : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩

theorem eq_placeTwo_of_two_mem {v : HeightOneSpectrum (𝓞 ℚ)}
    (h : (2 : 𝓞 ℚ) ∈ v.asIdeal) : v = placeTwo := by
  have hd : Rat.HeightOneSpectrum.natGenerator v ∣ 2 := by
    apply (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr
    simpa only [Nat.cast_ofNat, map_ofNat] using
      (Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) h)
  have hp := (Nat.prime_dvd_prime_iff_eq
    (Rat.HeightOneSpectrum.prime_natGenerator v) Nat.prime_two).mp hd
  apply Rat.HeightOneSpectrum.primesEquiv.injective
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  exact (Subtype.ext hp : Rat.HeightOneSpectrum.primesEquiv v = p).trans
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p).symm

theorem tamagawa_E32_eq_factor_two :
    ATK.BSDRefinada.tamagawa ATK.L4Base.E32 =
      ATK.BSDRefinada.fatorTamagawa ATK.L4Base.E32 placeTwo := by
  unfold ATK.BSDRefinada.tamagawa
  apply finprod_eq_single _ placeTwo
  intro v hv
  exact tamagawa_factor_one_away_from_two v (fun h => hv (eq_placeTwo_of_two_mem h))

open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base

theorem refined_E32_iff_factor_two :
    FormulaRefinada E32 ↔ Finite (sha E32) ∧ ∃ Lc : LFunctionContinued E32,
      coefLider Lc = ((periodo E32 * fatorTamagawa E32 placeTwo *
        Nat.card (sha E32) / 16 : ℝ) : ℂ) := by
  rw [formula_E32_iff, tamagawa_E32_eq_factor_two]

end ATK.BSDE32OddReduction

#print axioms ATK.BSDE32OddReduction.minimal_good_of_discriminant_unit
#print axioms ATK.BSDE32OddReduction.integralE_discriminant
#print axioms ATK.BSDE32OddReduction.good_at_primes_away_from_two
#print axioms ATK.BSDE32OddReduction.tamagawa_factor_one_away_from_two

#print axioms ATK.BSDE32OddReduction.eq_placeTwo_of_two_mem
#print axioms ATK.BSDE32OddReduction.tamagawa_E32_eq_factor_two

#print axioms ATK.BSDE32OddReduction.refined_E32_iff_factor_two
