import ATK.BSDTamagawaSecantPrecision20261231
import ATK.BSDTamagawaGradientBound20261231
namespace ATK.BSDTamagawaCollisionPrecision
open WeierstrassCurve WeierstrassCurve.Affine
open ATK.BSDEllipticReductionCollision ATK.BSDEllipticValuationComplement
open ATK.BSDTamagawaSecantPrecision ATK.BSDTamagawaGradientBound
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable [DecidableEq F]
variable (v : Valuation F Γ) (W : Affine F)
/-- Distinct affine points close at the prescribed precision differ by a
point whose affine x-coordinate is nonintegral.  This includes the tangent branch. -/
theorem collision_sub_x_at_precision {x₁ x₂ y₁ y₂ : F} {ρ : Γ} (hρ : 0 < ρ)
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (ha1 : v W.a₁ ≤ 1) (ha2 : v W.a₂ ≤ 1)
    (hx1 : v x₁ ≤ 1) (hx2 : v x₂ ≤ 1)
    (hdx : v (x₂-x₁) < ρ) (hdy : v (y₂-y₁) < ρ)
    (hunit : ρ ≤ v (2*y₁+W.a₁*x₁+W.a₃) ∨
      ρ ≤ v (3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁))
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
    have hden : v (y₁ - W.negY x₁ y₁) < ρ := by
      rw [← hy2, v.map_sub_swap]
      exact hdy
    have hden' : v (2*y₁+W.a₁*x₁+W.a₃) < ρ := by
      convert hden using 2
      unfold Affine.negY
      ring
    have hz : ρ ≤ v (3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) :=
      hunit.resolve_left (not_le_of_gt hden')
    have hs : 1 < v (W.slope x₁ x₁ y₁ y₁) := by
      rw [W.slope_of_Y_ne rfl hn]
      exact quotient_nonintegral_precision v (hden.trans_le hz) (sub_ne_zero.mpr hn)
    have hval := addX_valuation_of_nonintegral_slope v W ha1 ha2 hx1 hx2 hs
    rw [sub_eq_add_neg, ← hpq, Point.add_self_of_Y_ne hn]
    refine ⟨_, _, _, rfl, ?_⟩
    rw [hval]
    exact one_lt_pow₀ hs (by decide)
  · have hs := secant_nonintegral_at_precision v W hρ h₁.1 h₂.1 ha1 ha2 hx1 hx2 hx hdx hdy hunit
    have hval := addX_valuation_of_nonintegral_slope v W ha1 ha2 hx1 hx2 hs
    rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
    refine ⟨_, _, _, rfl, ?_⟩
    rw [hval]
    exact one_lt_pow₀ hs (by decide)



/-- Actual collision at discriminant precision: both coordinate differences
must be strictly smaller than the nonzero discriminant valuation. -/
theorem collision_at_discriminant_precision
    (hW : IntegralCoefficients v W) {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hx1 : v x₁ ≤ 1) (hx2 : v x₂ ≤ 1) (hy1 : v y₁ ≤ 1)
    (hD : v W.Δ ≠ 0)
    (hdx : v (x₂-x₁) < v W.Δ) (hdy : v (y₂-y₁) < v W.Δ)
    (hne : Point.some x₁ y₁ h₁ ≠ Point.some x₂ y₂ h₂) :
    ∃ (x y : F) (h : W.Nonsingular x y),
      Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ = Point.some x y h ∧ 1 < v x :=
  collision_sub_x_at_precision v W (zero_lt_iff.mpr hD) h₁ h₂ hW.a1 hW.a2 hx1 hx2 hdx hdy
    (gradient_bound v W hW h₁.1 hx1 hy1) hne


#print axioms collision_sub_x_at_precision
#print axioms collision_at_discriminant_precision
end ATK.BSDTamagawaCollisionPrecision
