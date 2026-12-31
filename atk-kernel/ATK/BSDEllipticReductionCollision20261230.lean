import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

namespace ATK.BSDEllipticReductionCollision
open WeierstrassCurve
open WeierstrassCurve.Affine
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable [DecidableEq F]
variable (v : Valuation F Γ) (W : Affine F)

private theorem mul_le_unit {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a*b) ≤ 1 := by
  rw [map_mul]
  simpa using mul_le_mul' ha hb

private theorem mul_lt_unit {a b : F} (ha : v a < 1) (hb : v b ≤ 1) :
    v (a*b) < 1 := by
  rw [map_mul]
  exact (mul_le_mul' (le_refl (v a)) hb).trans_lt (by simpa using ha)

private theorem quotient_nonintegral {a b : F} (ha : v a = 1)
    (hb : v b < 1) (hbn : b ≠ 0) : 1 < v (a/b) := by
  rw [v.map_div, ha, lt_div_iff₀ ((v.pos_iff).2 hbn), one_mul]
  exact hb

/-- A nonintegral slope forces its exact squared valuation in the resulting x-coordinate. -/
theorem addX_valuation_of_nonintegral_slope {x₁ x₂ l : F}
    (ha1 : v W.a₁ ≤ 1) (ha2 : v W.a₂ ≤ 1)
    (hx1 : v x₁ ≤ 1) (hx2 : v x₂ ≤ 1) (hl : 1 < v l) :
    v (W.addX x₁ x₂ l) = v l ^ 2 := by
  have hl2 : v l < v l ^ 2 := by
    rw [pow_two]
    simpa using mul_lt_mul_of_pos_right hl (zero_lt_one.trans hl)
  have hmul : v (W.a₁*l) ≤ v l := by
    rw [map_mul]
    simpa using mul_le_mul' ha1 (le_refl (v l))
  have hrest : v (W.a₁*l-W.a₂-x₁-x₂) ≤ v l :=
    v.map_sub_le (v.map_sub_le (v.map_sub_le hmul (ha2.trans hl.le)) (hx1.trans hl.le)) (hx2.trans hl.le)
  have heq : W.addX x₁ x₂ l = l^2 + (W.a₁*l-W.a₂-x₁-x₂) := by
    unfold Affine.addX
    ring
  rw [heq, v.map_add_eq_of_lt_left (hrest.trans_lt (by rwa [v.map_pow])), v.map_pow]

/-- Exact difference of the two affine curve equations, without discarding coordinates. -/
theorem affine_difference_identity {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) :
    (y₂-y₁)*(y₂+y₁+W.a₁*x₂+W.a₃) =
    (x₂-x₁)*(x₂^2+x₂*x₁+x₁^2+W.a₂*(x₂+x₁)+W.a₄-W.a₁*y₁) := by
  rw [W.equation_iff] at h₁ h₂
  linear_combination h₂-h₁

/-- Distinct-x same-reduction points yield a nonintegral slope for subtraction.
The disjunction is exactly that one reduced partial derivative is nonzero. -/
theorem secant_nonintegral_of_collision {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (ha1 : v W.a₁ ≤ 1) (ha2 : v W.a₂ ≤ 1)
    (hx1 : v x₁ ≤ 1) (hx2 : v x₂ ≤ 1)
    (hx : x₁ ≠ x₂) (hdx : v (x₂-x₁) < 1) (hdy : v (y₂-y₁) < 1)
    (hunit : v (2*y₁+W.a₁*x₁+W.a₃) = 1 ∨
      v (3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) = 1) :
    1 < v (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)) := by
  let u := y₂+y₁+W.a₁*x₂+W.a₃
  let z := x₂^2+x₂*x₁+x₁^2+W.a₂*(x₂+x₁)+W.a₄-W.a₁*y₁
  have hid : (y₂-y₁)*u = (x₂-x₁)*z := affine_difference_identity W h₁ h₂
  have hsl : W.slope x₁ x₂ y₁ (W.negY x₂ y₂) = -(u/(x₂-x₁)) := by
    rw [W.slope_of_X_ne hx]
    unfold Affine.negY u
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx.symm]
    ring
  rw [hsl, v.map_neg]
  rcases hunit with hy | hz
  · have hu : v u = 1 := by
      have he : u-(2*y₁+W.a₁*x₁+W.a₃) = (y₂-y₁)+(x₂-x₁)*W.a₁ := by
        unfold u
        ring
      have hh : v (u-(2*y₁+W.a₁*x₁+W.a₃)) < v (2*y₁+W.a₁*x₁+W.a₃) := by
        rw [he, hy]
        exact v.map_add_lt hdy (mul_lt_unit v hdx ha1)
      exact (v.map_eq_of_sub_lt hh).trans hy
    exact quotient_nonintegral v hu hdx (sub_ne_zero.mpr hx.symm)
  · have hz' : v z = 1 := by
      have he : z-(3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) =
        (x₂-x₁)*(x₂+x₁+x₁+W.a₂) := by
        unfold z
        ring
      have hh : v (z-(3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁)) <
          v (3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) := by
        rw [he, hz]
        exact mul_lt_unit v hdx (v.map_add_le (v.map_add_le (v.map_add_le hx2 hx1) hx1) ha2)
      exact (v.map_eq_of_sub_lt hh).trans hz
    have hzn : z ≠ 0 := by
      intro h0
      simp [h0] at hz'
    have hyn : y₂-y₁ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hid
      exact (mul_ne_zero (sub_ne_zero.mpr hx.symm) hzn) hid.symm
    have he : u/(x₂-x₁)=z/(y₂-y₁) := by
      apply (div_eq_div_iff (sub_ne_zero.mpr hx.symm) hyn).2
      simpa [mul_comm] using hid
    rw [he]
    exact quotient_nonintegral v hz' hdy hyn

/-- Same-reduction distinct affine points on a smooth reduced fiber differ by a
point whose affine x-coordinate is nonintegral.  This includes the tangent branch. -/
theorem collision_sub_x_nonintegral {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (ha1 : v W.a₁ ≤ 1) (ha2 : v W.a₂ ≤ 1)
    (hx1 : v x₁ ≤ 1) (hx2 : v x₂ ≤ 1)
    (hdx : v (x₂-x₁) < 1) (hdy : v (y₂-y₁) < 1)
    (hunit : v (2*y₁+W.a₁*x₁+W.a₃) = 1 ∨
      v (3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) = 1)
    (hne : Point.some x₁ y₁ h₁ ≠ Point.some x₂ y₂ h₂) :
    ∃ (x y : F) (h : W.Nonsingular x y), Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ = Point.some x y h ∧ 1 < v x := by
  classical
  by_cases hx : x₁ = x₂
  · subst x₂
    have hpq : Point.some x₁ y₁ h₁ = -Point.some x₁ y₂ h₂ :=
      (Point.X_eq_iff.mp rfl).resolve_left hne
    have hn : y₁ ≠ W.negY x₁ y₁ := by
      intro he
      apply hne
      -- recover P=Q if P=-P
      have hpp : Point.some x₁ y₁ h₁ = -Point.some x₁ y₁ h₁ := by
        simp only [Point.neg_some, Point.some.injEq]
        exact ⟨True.intro, he⟩
      calc
        Point.some x₁ y₁ h₁ = -Point.some x₁ y₁ h₁ := hpp
        _ = Point.some x₁ y₂ h₂ := by rw [hpq, neg_neg]
    have hy2 : y₂ = W.negY x₁ y₁ := by
      have hh := congrArg Neg.neg hpq
      rw [neg_neg, Point.neg_some, Point.some.injEq] at hh
      exact hh.2.symm
    have hden : v (y₁ - W.negY x₁ y₁) < 1 := by
      rw [← hy2, v.map_sub_swap]
      exact hdy
    have hden' : v (2*y₁+W.a₁*x₁+W.a₃) < 1 := by
      convert hden using 2
      unfold Affine.negY
      ring
    have hz : v (3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) = 1 :=
      hunit.resolve_left (ne_of_lt hden')
    have hs : 1 < v (W.slope x₁ x₁ y₁ y₁) := by
      rw [W.slope_of_Y_ne rfl hn]
      exact quotient_nonintegral v hz hden (sub_ne_zero.mpr hn)
    have hval := addX_valuation_of_nonintegral_slope v W ha1 ha2 hx1 hx2 hs
    rw [sub_eq_add_neg, ← hpq, Point.add_self_of_Y_ne hn]
    refine ⟨_, _, _, rfl, ?_⟩
    rw [hval]
    exact one_lt_pow₀ hs (by decide)
  · have hs := secant_nonintegral_of_collision v W h₁.1 h₂.1 ha1 ha2 hx1 hx2 hx hdx hdy hunit
    have hval := addX_valuation_of_nonintegral_slope v W ha1 ha2 hx1 hx2 hs
    rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
    refine ⟨_, _, _, rfl, ?_⟩
    rw [hval]
    exact one_lt_pow₀ hs (by decide)


/-- The residue map detects exactly the valuation-one elements of the integral ring. -/
theorem residue_ne_zero_iff_valuation_one (x : v.valuationSubring) :
    IsLocalRing.residue _ x ≠ 0 ↔ v (x : F) = 1 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, v.valuationSubring.valuation_eq_one_iff]
  have he := v.isEquiv_valuation_valuationSubring
  constructor
  · intro h
    apply le_antisymm x.property
    exact (he 1 x).mpr (by simpa using h.ge) |> (by simpa using ·)
  · intro h
    apply le_antisymm
    · exact (he x 1).mp (by simpa using h.le) |> (by simpa using ·)
    · exact (he 1 x).mp (by simpa using h.ge) |> (by simpa using ·)

/-- On the genuine smooth reduced fiber at least one full gradient is a unit,
deduced from the integral equation and unit discriminant, not assumed. -/
theorem gradient_unit_of_good_reduction (W0 : Affine v.valuationSubring)
    (x y : v.valuationSubring) (h : W0.Equation x y)
    (hD : v (W0.Δ : F) = 1) :
    v ((2*y+W0.a₁*x+W0.a₃ : v.valuationSubring) : F) = 1 ∨
    v ((3*x^2+2*W0.a₂*x+W0.a₄-W0.a₁*y : v.valuationSubring) : F) = 1 := by
  let q := IsLocalRing.residue v.valuationSubring
  have hd : (W0.map q).Δ ≠ 0 := by
    rw [W0.map_Δ q]
    exact (residue_ne_zero_iff_valuation_one v W0.Δ).2 hD
  have hn := ((W0.map q).equation_iff_nonsingular_of_Δ_ne_zero hd).1 (h.map q)
  rw [(W0.map q).nonsingular_iff'] at hn
  rcases hn.2 with hx | hy
  · right
    apply (residue_ne_zero_iff_valuation_one v _).1
    change q _ ≠ 0
    have hh : q (W0.a₁*y-(3*x^2+2*W0.a₂*x+W0.a₄)) ≠ 0 := by
      simpa only [map_sub, map_mul, map_add, map_pow, map_ofNat, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄] using hx
    rw [show 3*x^2+2*W0.a₂*x+W0.a₄-W0.a₁*y =
      -(W0.a₁*y-(3*x^2+2*W0.a₂*x+W0.a₄)) by ring, map_neg]
    exact neg_ne_zero.mpr hh
  · left
    apply (residue_ne_zero_iff_valuation_one v _).1
    change q _ ≠ 0
    simpa only [map_mul, map_add, map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃] using hy


/-- Equal residue classes are exactly the strict smallness of the full coordinate
difference.  This assertion remains distinct from equality in the original field. -/
theorem residue_eq_iff_difference_small (x y : v.valuationSubring) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ v ((x:F)-(y:F)) < 1 := by
  have hs : v ((x:F)-(y:F)) ≤ 1 := (x-y).property
  rw [lt_iff_le_and_ne, and_iff_right hs]
  have hh := not_congr (residue_ne_zero_iff_valuation_one v (x-y))
  simpa [not_ne_iff, map_sub, sub_eq_zero] using hh

/-- Exact collision on a model with unit discriminant: both coordinate residues
are retained. The affine difference lies at infinity in reduction. -/
theorem collision_good_model {W0 : Affine v.valuationSubring}
    {x₁ x₂ y₁ y₂ : v.valuationSubring}
    (hD : v (W0.Δ : F) = 1)
    (h₁ : (W0.map v.valuationSubring.subtype).Nonsingular (x₁:F) (y₁:F))
    (h₂ : (W0.map v.valuationSubring.subtype).Nonsingular (x₂:F) (y₂:F))
    (hx : IsLocalRing.residue _ x₁ = IsLocalRing.residue _ x₂)
    (hy : IsLocalRing.residue _ y₁ = IsLocalRing.residue _ y₂)
    (hne : Point.some _ _ h₁ ≠ Point.some _ _ h₂) :
    ∃ (x y : F) (h : (W0.map v.valuationSubring.subtype).Nonsingular x y),
      Point.some _ _ h₁ - Point.some _ _ h₂ = Point.some x y h ∧ 1 < v x := by
  have hEq : W0.Equation x₁ y₁ :=
    (W0.map_equation v.valuationSubring.subtype_injective x₁ y₁).1 h₁.1
  have hg := gradient_unit_of_good_reduction v W0 x₁ y₁ hEq hD
  exact collision_sub_x_nonintegral v _ h₁ h₂ W0.a₁.property W0.a₂.property
    x₁.property x₂.property ((residue_eq_iff_difference_small v x₂ x₁).mp hx.symm)
    ((residue_eq_iff_difference_small v y₂ y₁).mp hy.symm) hg hne

end ATK.BSDEllipticReductionCollision

#print axioms ATK.BSDEllipticReductionCollision.addX_valuation_of_nonintegral_slope
#print axioms ATK.BSDEllipticReductionCollision.affine_difference_identity
#print axioms ATK.BSDEllipticReductionCollision.secant_nonintegral_of_collision
#print axioms ATK.BSDEllipticReductionCollision.collision_sub_x_nonintegral
#print axioms ATK.BSDEllipticReductionCollision.residue_ne_zero_iff_valuation_one
#print axioms ATK.BSDEllipticReductionCollision.gradient_unit_of_good_reduction
#print axioms ATK.BSDEllipticReductionCollision.residue_eq_iff_difference_small
#print axioms ATK.BSDEllipticReductionCollision.collision_good_model
