import ATK.BSDEllipticSelmerCardinalityFormula20261230
open Field Classical
namespace ATK.BSDShaSelmerExhaustion
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient ATK.BSDEllipticUniversalKummer
open ATK.BSDEllipticSelmerCardinalityFormula ATK.FiniteTorsionLayers ATK.BSDShaLCMExhaustion

/-- The actual quotient surjection transports finite arithmetic Selmer to
finite Sha[n], with no residue of geometric divisibility. -/
theorem finite_sha_layer_of_finite_selmer (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) [Finite (EllipticSelmer E n)] :
    Finite (layer (sha E) n) :=
  Finite.of_surjective (selmerToSha E n) (selmer_to_sha_surjective E n hn)

/-- Prime Selmer finiteness suffices for finite Sha layers at arbitrary positive n. -/
theorem finite_sha_layers_of_prime_selmer (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hf : ∀ p : ℕ, p.Prime → Finite (EllipticSelmer E p))
    (n : ℕ) (hn : 0<n) : Finite (layer (sha E) n) := by
  apply finite_positive_layer_of_prime_layers (sha E) _ n hn
  intro p hp
  letI := hf p hp
  exact finite_sha_layer_of_finite_selmer E p hp.pos

/-- Uses the actual LCM exhaustion; an eventual constant B is sufficient,
but no uniform bound is postulated as a fact. -/
theorem sha_finite_from_prime_selmer_and_uniform_B (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hf : ∀ p : ℕ, p.Prime → Finite (EllipticSelmer E p))
    (hB : ∃ M : ℕ, ∀ k : ℕ, B (sha E) k ≤ M) : Finite (sha E) := by
  apply (sha_finite_iff_uniform_B E _).mpr hB
  intro p hp
  letI := hf p hp
  exact finite_sha_layer_of_finite_selmer E p hp.pos

#print axioms finite_sha_layer_of_finite_selmer
#print axioms finite_sha_layers_of_prime_selmer
#print axioms sha_finite_from_prime_selmer_and_uniform_B
end ATK.BSDShaSelmerExhaustion
