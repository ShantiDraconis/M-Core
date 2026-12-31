import ATK.BSDShaMinimumSplittingDegree20261231
import ATK.BSDEllipticDegreeParallelogram20261230
import ATK.BSDShaTorsion

/-! Consume the older native proof of universal n² torsion cardinality
(instead of retaining the obsolete symbolic prime-dimension premise).
The arithmetic degree bound uses actual Sha classes, no new axioms. -/
namespace ATK.BSDShaPeriodSquareBounds
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaMinimumSplittingDegree
open ATK.BSDEllipticSelmerAffineRepresentation ATK.BSDEllipticUniversalTorsionCardinality
open ATK.FiniteTorsionLayers

/-- Exact specialization of the historical geometric producer to E(Qbar)[n],
which is the torsion type used in the genuine Kummer/Selmer definitions. -/
theorem actual_geometric_torsion_card_square (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) : Nat.card (TorsionPoint E n) = n^2 := by
  haveI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  change Nat.card {Q : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point // n • Q=0} = n^2
  exact ATK.BSDEllipticDegreeParallelogram.card_all_torsion_square _ n hn.ne'

/-- The previously symbolic dimension parameter is determined in the actual
geometric model independently of BSD. -/
theorem actual_geometric_prime_rank_two (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    primeRank (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point p = 2 := by
  haveI : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  apply (card_all_iff_uniform_prime_rank_two (E.baseChange (AlgebraicClosure ℚ))).mp ?_ p hp
  intro n hn
  exact actual_geometric_torsion_card_square E n (Nat.pos_of_ne_zero hn)

/-- Unconditional period-index upper bound on the minimal splitting degree
of an actual class killed by n (not a bound on arbitrary representatives). -/
theorem minDegree_le_square (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (n : ℕ) (hn : 0<n) (ha : n • a = 0) :
    minDegree E a ≤ n^2 := by
  have h := minimum_le_geometric_torsion_card E a n hn ha
  rwa [actual_geometric_torsion_card_square E n hn] at h

/-- The order of an actual Sha class is always a positive integer. -/
theorem actual_period_pos (E : WeierstrassCurve ℚ) (a : sha E) : 0<addOrderOf a := by
  obtain ⟨n,hn,hkill⟩ := ATK.BSDShaTorsion.sha_torsion E a
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0,Nat.zero_dvd] at hd
  exact hn.ne' hd

/-- Exact all-period arithmetic sandwich, with no residual geometric
cardinality or dimension assumption. -/
theorem period_minDegree_square_sandwich (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) :
    addOrderOf a ∣ minDegree E a ∧
    addOrderOf a ≤ minDegree E a ∧ minDegree E a ≤ addOrderOf a ^ 2 := by
  have hd := period_dvd_minDegree E a
  exact ⟨hd,Nat.le_of_dvd (minDegree_pos E a) hd,
    minDegree_le_square E a (addOrderOf a) (actual_period_pos E a) (addOrderOf_nsmul_eq_zero a)⟩

/-- For every exact period, there exists an actual trivializing field whose
degree is a positive multiple of that period by a factor at most the period. -/
theorem minDegree_exact_multiplier (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) : ∃ j : ℕ, 0<j ∧ j≤addOrderOf a ∧
      minDegree E a = addOrderOf a*j := by
  obtain ⟨hd,hl,hu⟩ := period_minDegree_square_sandwich E a
  obtain ⟨j,hj⟩ := hd
  have hp := actual_period_pos E a
  have hm := minDegree_pos E a
  refine ⟨j,?_,?_,hj⟩
  · rw [hj] at hm
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0,mul_zero] at hm
    exact (Nat.lt_irrefl 0) hm
  · rw [hj,pow_two] at hu
    exact Nat.le_of_mul_le_mul_left hu hp

set_option pp.fullNames true
-- Re-audit the complete historical chain, with exact original types, no
-- residual theorem hypotheses hidden behind a local instance or axiom.
#check @ATK.BSDEllipticDegreeParallelogram.card_all_torsion_square
#check @ATK.BSDEllipticGenericFiber.actual_card_eq_reduced_degree
#check @ATK.BSDEllipticDegreeParallelogram.degree_parallelogram
#check @ATK.BSDEllipticDegreeParallelogram.degree_square
#print axioms ATK.BSDEllipticGenericX.generic_all
#print axioms ATK.BSDEllipticGenericX.all_n_divisible
#print axioms ATK.BSDEllipticDominantCoordinate.generic_all_intDegree
#print axioms ATK.BSDEllipticGenericFiber.actual_card_eq_reduced_degree
#print axioms ATK.BSDEllipticDegreeParallelogram.cross_kummer
#print axioms ATK.BSDEllipticDegreeParallelogram.degree_parallelogram
#print axioms ATK.BSDEllipticDegreeParallelogram.degree_square
#print axioms ATK.BSDEllipticDegreeParallelogram.card_all_torsion_square
#print axioms actual_geometric_torsion_card_square
#print axioms actual_geometric_prime_rank_two
#print axioms minDegree_le_square
#print axioms actual_period_pos
#print axioms period_minDegree_square_sandwich
#print axioms minDegree_exact_multiplier
end ATK.BSDShaPeriodSquareBounds
