import ATK.BSDShaAffineOrbitIndex20261231
import ATK.BSDShaPeriodSquareBounds20261231

/-! A computable finite-action criterion for determining an actual class's
minimal degree at its exact period. The number of affine orbits refines
just taking the orbit of zero. No local reciprocity or global BSD is assumed. -/
namespace ATK.BSDShaOrbitCountProducer
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaMinimumSplittingDegree ATK.BSDShaPeriodSquareBounds
open ATK.BSDShaAffineOrbitIndex ATK.BSDEllipticUniversalKummer
open ATK.BSDEllipticSelmerAffineRepresentation
open scoped BigOperators

/-- Number of orbits of the true affine action on geometric n-torsion. -/
noncomputable def affineOrbitCount (E : WeierstrassCurve ℚ) (n : ℕ) (g : cociclos E)
    (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) : ℕ :=
  letI := affineAction E n g hg
  Nat.card (Quotient (MulAction.orbitRel (absoluteGaloisGroup ℚ) (TorsionPoint E n)))

/-- Orbit averaging gives a bound on the minimum arithmetic splitting
degree of a genuine class. More affine orbits force a smaller degree. -/
theorem minDegree_mul_orbitCount_le_square (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (n : ℕ) (hn : 0<n) (g : cociclos E)
    (hclass : QuotientAddGroup.mk' (cobordos E) g = a.val)
    (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) :
    affineOrbitCount E n g hg * minDegree E a ≤ n^2 := by
  let G := absoluteGaloisGroup ℚ
  let T := TorsionPoint E n
  letI : MulAction G T := affineAction E n g hg
  letI : Finite T := pontosBar_n_torsion_finite E n hn
  letI : Fintype T := Fintype.ofFinite _
  let I := Quotient (MulAction.orbitRel G T)
  letI : Finite I := Finite.of_surjective (Quotient.mk (MulAction.orbitRel G T)) Quotient.mk_surjective
  letI : Fintype I := Fintype.ofFinite _
  letI (i : I) : Finite (G ⧸ MulAction.stabilizer G i.out) :=
    Finite.of_equiv (MulAction.orbit G i.out) (MulAction.orbitEquivQuotientStabilizer G i.out)
  letI (i : I) : Fintype (G ⧸ MulAction.stabilizer G i.out) := Fintype.ofFinite _
  let d := fun i : I => affineOrbitDegree E n g hg i.out
  have hsum : (∑ i : I, d i) = Nat.card T := by
    have he := Fintype.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G T)
    rw [Fintype.card_sigma] at he
    simp only [Fintype.card_eq_nat_card] at he
    exact he.symm
  have hmin (i : I) : minDegree E a ≤ d i :=
    minDegree_le E a (affine_orbit_degree_realized E n a g hclass hg i.out)
  have hc : affineOrbitCount E n g hg = Fintype.card I :=
    (Fintype.card_eq_nat_card (α:=I)).symm
  rw [hc]
  calc
    Fintype.card I * minDegree E a = ∑ _i : I, minDegree E a := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rfl
    _ ≤ ∑ i : I, d i := Finset.sum_le_sum fun i _ => hmin i
    _ = Nat.card T := hsum
    _ = n^2 := actual_geometric_torsion_card_square E n hn

/-- Sufficient concrete orbit criterion for attaining the exact period.
This can be checked for a specific Kummer representative without assuming
the desired rank, finitude or refined coefficient identity. -/
theorem minDegree_eq_period_of_many_affine_orbits (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (g : cociclos E)
    (hclass : QuotientAddGroup.mk' (cobordos E) g = a.val)
    (hg : ∀ σ, (addOrderOf a) • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0)
    (horbits : addOrderOf a ≤ affineOrbitCount E (addOrderOf a) g hg) :
    minDegree E a = addOrderOf a := by
  have hp := actual_period_pos E a
  have h := minDegree_mul_orbitCount_le_square E a _ hp g hclass hg
  have hu : addOrderOf a * minDegree E a ≤ addOrderOf a * addOrderOf a :=
    (Nat.mul_le_mul_right _ horbits).trans (by simpa only [pow_two] using h)
  exact le_antisymm (Nat.le_of_mul_le_mul_left hu hp)
    (period_minDegree_square_sandwich E a).2.1

/-- Prime period forces at most p affine orbits on E[p]. This constraint
is valid for every actual torsion lift of that class, not just a chosen one. -/
theorem affine_orbit_count_le_period (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (g : cociclos E)
    (hclass : QuotientAddGroup.mk' (cobordos E) g = a.val)
    (hg : ∀ σ, (addOrderOf a) • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) :
    affineOrbitCount E (addOrderOf a) g hg ≤ addOrderOf a := by
  have hp := actual_period_pos E a
  have h := minDegree_mul_orbitCount_le_square E a _ hp g hclass hg
  have hl := (period_minDegree_square_sandwich E a).2.1
  have hmul : affineOrbitCount E (addOrderOf a) g hg * addOrderOf a ≤ addOrderOf a * addOrderOf a :=
    (Nat.mul_le_mul_left _ hl).trans (by simpa only [pow_two] using h)
  exact Nat.le_of_mul_le_mul_right hmul hp

set_option pp.fullNames true
#print axioms affineOrbitCount
#print axioms minDegree_mul_orbitCount_le_square
#print axioms minDegree_eq_period_of_many_affine_orbits
#print axioms affine_orbit_count_le_period
end ATK.BSDShaOrbitCountProducer
