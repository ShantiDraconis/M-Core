import ATK.BSDEllipticSelmerNativeFiniteness20261230
import ATK.BSDEllipticAbsoluteInertiaExtension20261231
import ATK.BSDShaSelmerExhaustion20261230
import ATK.BSDShaRankStabilization20261230
open Classical Field NumberField WeierstrassCurve
open IsDedekindDomain HeightOneSpectrum
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient ATK.BSDEllipticSelmerHermite
open ATK.BSDEllipticSelmerNativeFiniteness ATK.BSDEllipticLocalSpectralValuation
open ATK.BSDEllipticAbsoluteInertiaExtension
open ATK.BSDShaSelmerExhaustion ATK.BSDEllipticSelmerCardinalityFormula
open ATK.BSDShaLCMExhaustion ATK.FiniteTorsionLayers ATK.LigacaoBSD ATK.BSDShaLayerDimensions
open scoped Valued
namespace ATK.BSDEllipticSelmerUnconditional

/-- Finiteness of the actual repository's elliptic Selmer group for each
positive n. The argument is native local inertia + Hermite–Minkowski,
not a finite-Sha hypothesis. -/
theorem finite_elliptic_selmer (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) : Finite (EllipticSelmer E n) := by
  apply finite_selmer_from_local_lifting E n hn
  intro p M _ τ hτ
  letI : CharZero (p.adicCompletion ℚ) := charZero_of_injective_algebraMap (algebraMap ℚ (p.adicCompletion ℚ)).injective
  exact absolute_inertia_extension (p.adicCompletion ℚ) M τ hτ

theorem finite_sha_layer (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) : Finite (layer (sha E) n) := by
  letI := finite_elliptic_selmer E n hn
  exact finite_sha_layer_of_finite_selmer E n hn

theorem sha_layer_cardinality (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    Nat.card (layer (sha E) n) =
      Nat.card (EllipticSelmer E n) /
        (n ^ (postoMW E).toNat * Nat.card (layer E.toAffine.Point n)) := by
  letI := finite_elliptic_selmer E n hn
  exact sha_layer_cardinality_formula E n hn

theorem sha_exact_B (E : WeierstrassCurve ℚ) [E.IsElliptic] (k : ℕ) :
    B (sha E) k =
      Nat.card (EllipticSelmer E (scale k)) /
        (scale k ^ (postoMW E).toNat * Nat.card (layer E.toAffine.Point (scale k))) := by
  letI := finite_elliptic_selmer E (scale k) (scale_pos k)
  exact sha_B_lcm_formula E k

theorem sha_uniform_B_residual (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Finite (sha E) ↔ ∃ M : ℕ, ∀ k, B (sha E) k ≤ M :=
  sha_finite_iff_uniform_B E (fun p hp => finite_sha_layer E p hp.pos)

theorem sha_uniform_J_residual (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Finite (sha E) ↔ ∃ N : ℕ, ∀ k, J (sha E) k ≤ N :=
  sha_finite_iff_uniform_J E (fun p hp => finite_sha_layer E p hp.pos)

theorem sha_primary_rank_stabilizes (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    ∃ K d : ℕ, ∀ k ≥ K, imageRank (sha E) p k = d :=
  primary_rank_stabilizes (sha E) p hp (finite_sha_layer E p hp.pos)

theorem sha_primary_tail_cardinality (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p K d m : ℕ) (hp : p.Prime) (h : ∀ k ≥ K, imageRank (sha E) p k = d) :
    Nat.card (layer (sha E) (p^(K+m))) =
      Nat.card (layer (sha E) (p^K)) * p^(m*d) :=
  positive_rank_tail_card_growth (sha E) p K d m hp (finite_sha_layer E p hp.pos) h

#print axioms finite_elliptic_selmer
#print axioms finite_sha_layer
#print axioms sha_layer_cardinality
#print axioms sha_exact_B
#print axioms sha_uniform_B_residual
#print axioms sha_uniform_J_residual
#print axioms sha_primary_rank_stabilizes
#print axioms sha_primary_tail_cardinality
end ATK.BSDEllipticSelmerUnconditional
