import ATK.BSDEllipticIntegralCoordinates20261230
import Mathlib.RingTheory.Valuation.LocalSubring
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDEllipticPrimeToResidueTorsion
open ATK.BSDEllipticDegreeParallelogram ATK.BSDEllipticIntegralCoordinates
open ATK.BSDEllipticProjectiveCoordinates
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Any positive multiplier that is a unit in the valuation ring has no
nonzero torsion point with nonintegral x-coordinate.
The actual curve is used, and no good-reduction hypothesis is required for
this formal-neighbourhood assertion. -/
theorem torsion_x_integral (V : ValuationSubring K) (E : WeierstrassCurve V)
    [(E.map (algebraMap V K)).IsElliptic] (k : ℕ)
    (hu : IsUnit ((k+1:ℕ):V)) (z w : K)
    (h : (E.map (algebraMap V K)).toAffine.Nonsingular z w)
    (hz : (k+1) • Point.some z w h=0) : z ∈ V := by
  let f := algebraMap V K
  let W := E.map f
  let q := (integralPair E k).2
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  have hmap : q.map f=normQ W k := (integralPair_map f hf E k).2
  have hq : q.leadingCoeff=((k+1:ℕ):V)^2 := integralPair_Q_lc f hf E k
  have hunit : IsUnit q.leadingCoeff := by rw [hq]; exact hu.pow 2
  obtain ⟨u,huq⟩ := hunit
  have hroot := (actual_torsion_iff_denom_root W k z w h).mp hz
  have hroot' : aeval z q=0 := by
    rw [Polynomial.aeval_def,eval₂_eq_eval_map,hmap]
    simp [normQ,Polynomial.IsRoot.def.mp hroot]
  have hmonic : (q*C (↑u⁻¹:V)).Monic := by
    unfold Monic
    rw [leadingCoeff_mul,leadingCoeff_C,←huq,Units.mul_inv]
  have hi : IsIntegral V z := ⟨q*C (↑u⁻¹:V),hmonic,by
    change (aeval z) (q*C (↑u⁻¹:V))=0
    rw [map_mul,hroot',zero_mul]⟩
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [←hx]
  exact x.property

/-- The complement of the affine integral region is disjoint from all
positive-multiplier torsion whenever the multiplier is a valuation unit. -/
theorem nsmul_ne_zero_of_nonintegral_x (V : ValuationSubring K) (E : WeierstrassCurve V)
    [(E.map (algebraMap V K)).IsElliptic] (n : ℕ) (hn : n≠0)
    (hu : IsUnit (n:V)) (z w : K)
    (h : (E.map (algebraMap V K)).toAffine.Nonsingular z w) (hz : z∉V) :
    n • Point.some z w h≠0 := by
  cases n with
  | zero => contradiction
  | succ k => exact fun he => hz (torsion_x_integral V E k hu z w h he)

set_option pp.fullNames true
#print axioms torsion_x_integral
#print axioms nsmul_ne_zero_of_nonintegral_x
end ATK.BSDEllipticPrimeToResidueTorsion
