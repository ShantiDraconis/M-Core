
import ATK.BSDRefinada
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
open Classical WeierstrassCurve IsDedekindDomain HeightOneSpectrum IsDiscreteValuationRing NumberField
open scoped algebraMap
namespace ATK.BSDEllipticFiniteBadPlaces

theorem minimal_good_of_discriminant_unit
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (h : valuation K (maximalIdeal R) W.Δ = 1) : (W.minimal R).HasGoodReduction R := by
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

noncomputable def badPlaces (E : WeierstrassCurve ℚ) (n : ℕ) :
    Set (HeightOneSpectrum (𝓞 ℚ)) :=
  Support (𝓞 ℚ) E.a₁ ∪ Support (𝓞 ℚ) E.a₂ ∪ Support (𝓞 ℚ) E.a₃ ∪
  Support (𝓞 ℚ) E.a₄ ∪ Support (𝓞 ℚ) E.a₆ ∪
  Support (𝓞 ℚ) E.Δ ∪ Support (𝓞 ℚ) E.Δ⁻¹ ∪
  Support (𝓞 ℚ) (n:ℚ)⁻¹

theorem badPlaces_finite (E : WeierstrassCurve ℚ) (n : ℕ) :
    (badPlaces E n).Finite := by
  unfold badPlaces
  repeat' apply Set.Finite.union
  all_goals exact Support.finite _ _

theorem good_and_n_unit_outside_badPlaces (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : n≠0) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v∉badPlaces E n) :
    ((E.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) ∧
    v.valuation ℚ (n:ℚ)=1 := by
  classical
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W := E.baseChange K
  simp only [badPlaces,Set.mem_union,not_or,Support,Set.mem_setOf_eq,not_lt] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h6⟩,hΔ⟩,hΔinv⟩,hninv⟩
  have lift (a : ℚ) (ha : v.valuation ℚ a ≤ 1) :
      ∃ r : R, algebraMap R K r=algebraMap ℚ K a := by
    refine ⟨⟨algebraMap ℚ K a,?_⟩,rfl⟩
    rw [mem_adicCompletionIntegers]
    change Valued.v (algebraMap ℚ (v.adicCompletion ℚ) a) ≤ 1
    rw [algebraMap_adicCompletion,Function.comp_apply,Algebra.algebraMap_self_apply,adicCompletion.valued_coe]
    exact ha
  have hW : IsIntegral R W := by
    apply isIntegral_of_exists_lift
    all_goals first | exact lift E.a₁ h1 | exact lift E.a₂ h2 | exact lift E.a₃ h3 | exact lift E.a₄ h4 | exact lift E.a₆ h6
  letI := hW
  have hΔ0 : E.Δ ≠ 0 := (E.isUnit_Δ).ne_zero
  have hΔv : v.valuation ℚ E.Δ=1 := by
    apply le_antisymm hΔ
    rw [map_inv₀] at hΔinv
    rcases inv_le_one_iff₀.mp hΔinv with h|h
    · exact ((by simpa [hΔ0] : v.valuation ℚ E.Δ≠0) (le_antisymm h zero_le)).elim
    · exact h
  have hgn : v.valuation ℚ (n:ℚ)=1 := by
    apply le_antisymm
    · simpa using v.valuation_le_one (K:=ℚ) (n : 𝓞 ℚ)
    · rw [map_inv₀] at hninv
      rcases inv_le_one_iff₀.mp hninv with h|h
      · exact ((by simpa [hn] : v.valuation ℚ (n:ℚ)≠0) (le_antisymm h zero_le)).elim
      · exact h
  refine ⟨?_,hgn⟩
  apply minimal_good_of_discriminant_unit R K W
  obtain ⟨r,hr⟩ := Δ_integral_of_isIntegral R W
  rw [←hr,valuation_eq_one_iff_notMem]
  intro hbad
  have hu : IsUnit r := by
    apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    change Valued.v (algebraMap R K r)=1
    rw [hr]
    rw [show W.Δ = algebraMap ℚ K E.Δ by simp [W,WeierstrassCurve.baseChange,map_Δ]]
    change Valued.v (algebraMap ℚ (v.adicCompletion ℚ) E.Δ)=1
    rw [algebraMap_adicCompletion,Function.comp_apply,Algebra.algebraMap_self_apply,adicCompletion.valued_coe]
    exact hΔv
  exact ((IsLocalRing.mem_maximalIdeal _).mp hbad) hu

#print axioms minimal_good_of_discriminant_unit
#print axioms badPlaces_finite
#print axioms good_and_n_unit_outside_badPlaces

/-- The finite set of rational primes corresponding to the explicit finite
place support. -/
noncomputable def badRationalPrimes (E : WeierstrassCurve ℚ) (n : ℕ) : Finset ℕ :=
  ((badPlaces_finite E n).image Rat.HeightOneSpectrum.natGenerator).toFinset

theorem badRationalPrimes_prime (E : WeierstrassCurve ℚ) (n : ℕ) :
    ∀ p ∈ badRationalPrimes E n, Nat.Prime p := by
  intro p hp
  have h : p ∈ Rat.HeightOneSpectrum.natGenerator '' badPlaces E n := by
    simpa only [badRationalPrimes,Set.Finite.mem_toFinset] using hp
  obtain ⟨v,_,rfl⟩ := h
  exact Rat.HeightOneSpectrum.prime_natGenerator v

theorem good_and_n_unit_at_primes_outside (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : n≠0) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : Rat.HeightOneSpectrum.natGenerator v ∉ badRationalPrimes E n) :
    ((E.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) ∧
    v.valuation ℚ (n:ℚ)=1 := by
  apply good_and_n_unit_outside_badPlaces E n hn v
  intro hV
  apply hv
  rw [badRationalPrimes,Set.Finite.mem_toFinset]
  exact ⟨v,hV,rfl⟩

#print axioms badRationalPrimes_prime
#print axioms good_and_n_unit_at_primes_outside

end ATK.BSDEllipticFiniteBadPlaces

