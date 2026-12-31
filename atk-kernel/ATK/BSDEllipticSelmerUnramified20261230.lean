
import ATK.BSDTraceDualBound20261230
import ATK.BSDEllipticSelmerHermite20261230

open Field Classical NumberField
namespace ATK.BSDEllipticSelmerUnramified
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient
open ATK.BSDEllipticSelmerAffineRepresentation ATK.BSDEllipticUniversalKummer
open ATK.BSDEllipticAffineField ATK.BSDEllipticSelmerHermite
open ATK.BSDTraceDualBound

/-- The only remaining arithmetic premise is the common *native* ramification
support for the actual affine field of every Selmer cocycle. -/
theorem finite_selmer_of_common_unramified
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hU : ∀ z : selmerZ E n, ∀ p : ℕ, p.Prime → p∉S →
      Algebra.IsUnramifiedIn (𝓞 (selmerField E n hn z)) (Ideal.span {(p:ℤ)})) :
    Finite (EllipticSelmer E n) := by
  let M := Nat.card (TorsionPoint E n) ^ (Nat.card (TorsionPoint E n)+1)
  let D := (∏ p ∈ S, p) ^ (M*M*(M+1))
  apply finite_selmer_of_uniform_discriminant E n hn D
  intro z
  let L := selmerField E n hn z
  letI : FiniteDimensional ℚ L := selmerField_finite E n hn z
  letI : NumberField L := @NumberField.mk _ _ inferInstance (selmerField_finite E n hn z)
  letI : IsGalois ℚ L := affineField_galois E n hn z.val (selmerZ_torsion E n z)
  have hM : Module.finrank ℚ L ≤ M :=
    affineField_degree_bound E n hn z.val (selmerZ_torsion E n z)
  have hB : (NumberField.discr L).natAbs ≤ D :=
    discriminant_bound_of_unramified L S hS (hU z) M hM
  change |NumberField.discr L| ≤ (D:ℤ)
  rw [←Int.natCast_natAbs]
  exact_mod_cast hB

/-- Actual Sha[n] is finite under the same sole common ramification support. -/
theorem finite_sha_n_of_common_unramified
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hU : ∀ z : selmerZ E n, ∀ p : ℕ, p.Prime → p∉S →
      Algebra.IsUnramifiedIn (𝓞 (selmerField E n hn z)) (Ideal.span {(p:ℤ)})) :
    Finite (ATK.FiniteTorsionLayers.layer (sha E) n) := by
  letI : Finite (EllipticSelmer E n) := finite_selmer_of_common_unramified E n hn S hS hU
  exact Finite.of_surjective (selmerToSha E n) (selmer_to_sha_surjective E n hn)

#print axioms finite_selmer_of_common_unramified
#print axioms finite_sha_n_of_common_unramified
end ATK.BSDEllipticSelmerUnramified

