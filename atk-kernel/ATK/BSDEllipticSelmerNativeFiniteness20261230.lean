import ATK.BSDEllipticSelmerCompletionConsumer20261230
import ATK.BSDEllipticGlobalGoodModel20261230
open Classical Field NumberField WeierstrassCurve
open IsDedekindDomain HeightOneSpectrum
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient ATK.BSDEllipticSelmerHermite
open ATK.BSDEllipticSelmerCompletionConsumer ATK.BSDCompletionLiesOver
open ATK.BSDEllipticLocalSpectralValuation ATK.BSDEllipticNativeInertiaLinear
open ATK.BSDEllipticGlobalGoodModel ATK.BSDEllipticFiniteBadPlaces
open ATK.BSDInertiaUnramified ATK.BSDEllipticSelmerUnramified
open scoped Valued NNReal
namespace ATK.BSDEllipticSelmerNativeFiniteness

/-- Transport the local arithmetic lifting result into the original Selmer
consumer, without any hypothesis on the size of Sha. -/
theorem finite_selmer_from_local_lifting
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
    (lift : ∀ (p : HeightOneSpectrum (𝓞 ℚ))
      (M : IntermediateField (p.adicCompletion ℚ) (AlgebraicClosure (p.adicCompletion ℚ)))
      [FiniteDimensional (p.adicCompletion ℚ) M]
      (τ : M ≃ₐ[p.adicCompletion ℚ] M),
      (∀ x : M, spectralValuation (p.adicCompletion ℚ) M x ≤ 1 →
        spectralValuation (p.adicCompletion ℚ) M (τ x-x) < 1) →
      ∃ σ : absoluteGaloisGroup (p.adicCompletion ℚ),
        (∀ x : M, gal σ (x : AlgebraicClosure (p.adicCompletion ℚ)) = (τ x : AlgebraicClosure (p.adicCompletion ℚ))) ∧
        (∀ x, adicSpectralValuation p x ≤ 1 → adicSpectralValuation p (gal σ x-x) < 1)) :
    Finite (EllipticSelmer E n) := by
  apply finite_selmer_of_trivial_affine_inertia E n hn (badRationalPrimes E n) (badRationalPrimes_prime E n)
  intro z r hr hbad J hJ hJq
  let L := selmerField E n hn z
  letI : NumberField L := @NumberField.mk _ _ inferInstance (selmerField_finite E n hn z)
  letI : IsGalois ℚ L := ATK.BSDEllipticAffineField.affineField_galois E n hn z.val (selmerZ_torsion E n z)
  let q : Ideal ℤ := Ideal.span {(r:ℤ)}
  have hqne : q ≠ ⊥ := by simp [q,hr.ne_zero]
  haveI : q.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hr)
  have hJne : J ≠ ⊥ := by
    intro he
    apply hqne
    rw [J.over_def q,he,Ideal.under_bot]
  let P : HeightOneSpectrum (𝓞 L) := ⟨J,hJ,hJne⟩
  let p : HeightOneSpectrum (𝓞 ℚ) := P.under (𝓞 ℚ)
  letI : P.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hq' : p.asIdeal.under ℤ=q := by
    change (J.under (𝓞 ℚ)).under ℤ=q
    rw [Ideal.under_under,←J.over_def q]
  have hnat : Rat.HeightOneSpectrum.natGenerator p=r := rational_prime_generator_of_under_eq p r hq'
  have hp : p∉badPlaces E n := by
    intro hh
    apply hbad
    rw [badRationalPrimes,Set.Finite.mem_toFinset]
    exact ⟨p,hh,hnat⟩
  apply le_antisymm
  · intro τ ht
    let e := Ideal.inertiaEquiv P.asIdeal (galRestrict ℤ ℚ L (𝓞 L)) (fun a b => by
      apply IsFractionRing.injective (𝓞 L) L
      change algebraMap (𝓞 L) L (galRestrict ℤ ℚ L (𝓞 L) a b) = a (algebraMap (𝓞 L) L b)
      exact algebraMap_galRestrict_apply ℤ a b)
    have hτ : galRestrict ℤ ℚ L (𝓞 L) τ ∈ P.asIdeal.inertia ((𝓞 L) ≃ₐ[ℤ] (𝓞 L)) := (e ⟨τ,ht⟩).property
    have hv := native_inertia_valuation_eq P τ hτ
    have hres := native_inertia_residue_small P τ hτ
    obtain ⟨σ,hσ,hσres⟩ := lift p (completionRange p P) (rangeAut p P τ hv)
      (rangeAut_residue_small p P τ hv hres)
    have he := affine_aut_eq_one_of_local_extension E n hn z p hp P τ hv σ hσres
      (fun x => hσ (completionRangeEquiv p P x))
    exact Subgroup.mem_bot.mpr he
  · exact bot_le

#print axioms finite_selmer_from_local_lifting
end ATK.BSDEllipticSelmerNativeFiniteness
