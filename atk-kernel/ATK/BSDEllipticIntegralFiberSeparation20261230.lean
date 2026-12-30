import ATK.BSDEllipticReductionCollision20261230
import ATK.BSDEllipticPrimeToResidueTorsion20261230
import ATK.BSDEllipticValuationComplement20261230

open Classical WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDEllipticIntegralFiberSeparation
variable {F Γ : Type*} [Field F] [CharZero F] [IsAlgClosed F]
variable [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ)

/-- A good-reduction integral fibre cannot contain two distinct affine
points whose difference is torsion of order dividing a valuation unit.
This uses actual projective coordinate denominators, not an assumed
prime-to-residue reduction theorem. -/
theorem integral_collision_torsion_injective {E : Affine v.valuationSubring}
    (hD : v (E.Δ : F) = 1) (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : v.valuationSubring))
    {x₁ x₂ y₁ y₂ : v.valuationSubring}
    (h₁ : (E.map v.valuationSubring.subtype).Nonsingular (x₁:F) (y₁:F))
    (h₂ : (E.map v.valuationSubring.subtype).Nonsingular (x₂:F) (y₂:F))
    (hx : IsLocalRing.residue _ x₁ = IsLocalRing.residue _ x₂)
    (hy : IsLocalRing.residue _ y₁ = IsLocalRing.residue _ y₂)
    (htor : n • (Point.some _ _ h₁ - Point.some _ _ h₂) = 0) :
    Point.some _ _ h₁ = Point.some _ _ h₂ := by
  by_contra hne
  obtain ⟨x,y,h,hsub,hx'⟩ := ATK.BSDEllipticReductionCollision.collision_good_model v
    hD h₁ h₂ hx hy hne
  rw [hsub] at htor
  have hDne : (E.map v.valuationSubring.subtype).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    intro h0
    change (E.Δ : F)=0 at h0
    rw [h0,map_zero] at hD
    exact zero_ne_one hD
  letI : (E.map (algebraMap v.valuationSubring F)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr hDne⟩
  exact (ATK.BSDEllipticPrimeToResidueTorsion.nsmul_ne_zero_of_nonintegral_x
    v.valuationSubring E n hn hu x y h (not_le.mpr hx')) htor

/-- Integral x and y of every affine point killed by a valuation-unit
multiplier. Both coordinates are retained, giving the genuine residue
pair needed by the separation theorem. -/
theorem prime_to_residue_torsion_integral_pair (E : Affine v.valuationSubring)
    [(E.map (algebraMap v.valuationSubring F)).IsElliptic]
    (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : v.valuationSubring))
    (x y : F) (h : (E.map v.valuationSubring.subtype).Nonsingular x y)
    (htor : n • Point.some x y h = 0) : v x ≤ 1 ∧ v y ≤ 1 := by
  have hx : v x ≤ 1 := by
    by_contra! hx
    exact (ATK.BSDEllipticPrimeToResidueTorsion.nsmul_ne_zero_of_nonintegral_x
       v.valuationSubring E n hn hu x y h (not_le.mpr hx)) htor
  have hW : ATK.BSDEllipticValuationComplement.IntegralCoefficients v
      (E.map v.valuationSubring.subtype) :=
    ⟨E.a₁.property,E.a₂.property,E.a₃.property,E.a₄.property,E.a₆.property⟩
  exact ⟨hx,(ATK.BSDEllipticValuationComplement.integral_coordinate_iff v _ hW h.1).mp hx⟩

#print axioms integral_collision_torsion_injective
#print axioms prime_to_residue_torsion_integral_pair
end ATK.BSDEllipticIntegralFiberSeparation
