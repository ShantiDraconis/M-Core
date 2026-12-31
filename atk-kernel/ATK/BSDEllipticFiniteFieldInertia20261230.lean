import ATK.BSDEllipticSpecializedMultiplication20261230
import ATK.BSDEllipticReductionCollision20261230
import ATK.BSDEllipticValuationComplement20261230
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDEllipticFiniteFieldInertia
open ATK.BSDEllipticIntegralCoordinates ATK.BSDEllipticSpecializedMultiplication
open ATK.BSDEllipticReductionCollision ATK.BSDEllipticValuationComplement
variable {F : Type*} [Field F] [CharZero F]

/-- No algebraic closure hypothesis on the valued field itself. The integral
polynomial relation descends from algebraic geometry via specialization,
then integrally closedness is used on the original valuation subring. -/
theorem torsion_x_integral_any (V : ValuationSubring F) (E : WeierstrassCurve V)
    [(E.map (algebraMap V F)).IsElliptic] (k : ℕ)
    (hu : IsUnit ((k+1:ℕ):V)) (z w : F)
    (h : (E.map (algebraMap V F)).toAffine.Nonsingular z w)
    (hz : (k+1) • Point.some z w h=0) : z∈V := by
  let g := algebraMap V F
  let f := (algebraMap F (AlgebraicClosure F)).comp g
  have hg : Function.Injective g := fun _ _ h => Subtype.ext h
  have hf : Function.Injective f := (algebraMap F (AlgebraicClosure F)).injective.comp hg
  haveI : (E.map f).IsElliptic := by
    rw [←WeierstrassCurve.map_map]
    infer_instance
  let q := (integralPair E k).2
  have hq : q.leadingCoeff=((k+1:ℕ):V)^2 := integralPair_Q_lc f hf E k
  have hunit : IsUnit q.leadingCoeff := by rw [hq]; exact hu.pow 2
  obtain ⟨u,huq⟩ := hunit
  have hroot := (specialized_torsion_iff f hf g E k z w h).mp hz
  have hroot' : aeval z q=0 := by rw [Polynomial.aeval_def,eval₂_eq_eval_map]; exact hroot
  have hmonic : (q*C (↑u⁻¹:V)).Monic := by
    unfold Monic
    rw [leadingCoeff_mul,leadingCoeff_C,←huq,Units.mul_inv]
  have hi : IsIntegral V z := ⟨q*C (↑u⁻¹:V),hmonic,by
    change (aeval z) (q*C (↑u⁻¹:V))=0
    rw [map_mul,hroot',zero_mul]⟩
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [←hx]
  exact x.property

theorem nsmul_ne_zero_of_nonintegral_x_any (V : ValuationSubring F) (E : WeierstrassCurve V)
    [(E.map (algebraMap V F)).IsElliptic] (n : ℕ) (hn : n≠0)
    (hu : IsUnit (n:V)) (z w : F)
    (h : (E.map (algebraMap V F)).toAffine.Nonsingular z w) (hz : z∉V) :
    n • Point.some z w h≠0 := by
  cases n with
  | zero => contradiction
  | succ k => exact fun he => hz (torsion_x_integral_any V E k hu z w h he)

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ)

/-- Two integral points with the same residual coordinates and valuation-unit
torsion difference coincide, in the original field (possibly a number field). -/
theorem integral_collision_torsion_injective_any {E : Affine v.valuationSubring}
    (hD : v (E.Δ : F) = 1) (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : v.valuationSubring))
    {x₁ x₂ y₁ y₂ : v.valuationSubring}
    (h₁ : (E.map v.valuationSubring.subtype).Nonsingular (x₁:F) (y₁:F))
    (h₂ : (E.map v.valuationSubring.subtype).Nonsingular (x₂:F) (y₂:F))
    (hx : IsLocalRing.residue _ x₁ = IsLocalRing.residue _ x₂)
    (hy : IsLocalRing.residue _ y₁ = IsLocalRing.residue _ y₂)
    (htor : n • (Point.some _ _ h₁ - Point.some _ _ h₂) = 0) :
    Point.some _ _ h₁ = Point.some _ _ h₂ := by
  by_contra hne
  obtain ⟨x,y,h,hsub,hx'⟩ := collision_good_model v hD h₁ h₂ hx hy hne
  rw [hsub] at htor
  have hDne : (E.map v.valuationSubring.subtype).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    intro h0
    change (E.Δ : F)=0 at h0
    rw [h0,map_zero] at hD
    exact zero_ne_one hD
  letI : (E.map (algebraMap v.valuationSubring F)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr hDne⟩
  exact (nsmul_ne_zero_of_nonintegral_x_any
    v.valuationSubring E n hn hu x y h (not_le.mpr hx')) htor

theorem prime_to_residue_torsion_integral_pair_any (E : Affine v.valuationSubring)
    [(E.map (algebraMap v.valuationSubring F)).IsElliptic]
    (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : v.valuationSubring))
    (x y : F) (h : (E.map v.valuationSubring.subtype).Nonsingular x y)
    (htor : n • Point.some x y h = 0) : v x ≤ 1 ∧ v y ≤ 1 := by
  have hx : v x ≤ 1 := by
    by_contra! hx
    exact (nsmul_ne_zero_of_nonintegral_x_any
       v.valuationSubring E n hn hu x y h (not_le.mpr hx)) htor
  have hW : IntegralCoefficients v
      (E.map v.valuationSubring.subtype) :=
    ⟨E.a₁.property,E.a₂.property,E.a₃.property,E.a₄.property,E.a₆.property⟩
  exact ⟨hx,(integral_coordinate_iff v _ hW h.1).mp hx⟩

set_option pp.fullNames true
#print axioms torsion_x_integral_any
#print axioms nsmul_ne_zero_of_nonintegral_x_any
#print axioms integral_collision_torsion_injective_any
#print axioms prime_to_residue_torsion_integral_pair_any
end ATK.BSDEllipticFiniteFieldInertia
