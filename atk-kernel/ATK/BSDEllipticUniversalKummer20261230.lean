import ATK.BSDEllipticUniversalDivision20261230
import ATK.BSDEllipticKummerExact20261230
import ATK.BSDEllipticSelmerDegreeBound20261230
open Field Classical WeierstrassCurve
namespace ATK.BSDEllipticUniversalKummer
open ATK.BSDRefinada ATK.BSDEllipticSelmerLocalLift
open ATK.BSDEllipticSelmerQuotient ATK.BSDEllipticKummerExact
open ATK.BSDEllipticGenericX ATK.FiniteTorsionLayers
open ATK.BSDEllipticSelmerAffineRepresentation ATK.BSDEllipticSelmerDegreeBound

/-- The native arithmetic curve's geometric points are divisible by every
positive integer. No divisibility premise remains. -/
theorem pontosBar_n_divisible (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (P : PontosBar E ℚ) : ∃ Q : PontosBar E ℚ, n • Q = P := by
  letI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  exact all_n_divisible (E.baseChange (AlgebraicClosure ℚ)) n hn.ne' P

theorem pontosBar_n_torsion_finite (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) : Finite (TorsionPoint E n) := by
  letI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  exact all_n_torsion_finite (E.baseChange (AlgebraicClosure ℚ)) n hn.ne'

/-- Actual Sha[n] lift, after eliminating the geometric premise. -/
theorem sha_n_lift (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (a : sha E) (ha : n • a = 0) :
    ∃ g : cociclos E, g ∈ shaZ E ∧
      (∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) ∧
      QuotientAddGroup.mk' (cobordos E) g = a.val :=
  sha_n_lifts_to_local_elliptic_cocycle E n (pontosBar_n_divisible E n hn) a ha

/-- Actual Selmer-to-Sha[n] quotient map surjects for all n>0. -/
theorem selmer_to_sha_surjective (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n) :
    Function.Surjective (selmerToSha E n) :=
  selmerToSha_surjective_of_division E n (pontosBar_n_divisible E n hn)

noncomputable def universalKummerInjection (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :=
  kummerQuotient E n (pontosBar_n_divisible E n hn)

theorem universalKummerInjection_injective (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    Function.Injective (universalKummerInjection E n hn) :=
  kummerQuotient_injective E n (pontosBar_n_divisible E n hn)

/-- Concrete finite index bound for every n>0, after eliminating the
geometric torsion finiteness hypothesis. Ramification control remains separate. -/
theorem native_affine_kernel_index_bound (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (g : cociclos E)
    (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) :
    (affineRepresentation E n g hg).ker.index ≤
      (Nat.card (TorsionPoint E n)) ^ (Nat.card (TorsionPoint E n) + 1) := by
  letI := pontosBar_n_torsion_finite E n hn
  exact affine_kernel_index_bound E n g hg

#print axioms pontosBar_n_divisible
#print axioms pontosBar_n_torsion_finite
#print axioms sha_n_lift
#print axioms selmer_to_sha_surjective
#print axioms universalKummerInjection
#print axioms universalKummerInjection_injective
#print axioms native_affine_kernel_index_bound
end ATK.BSDEllipticUniversalKummer
