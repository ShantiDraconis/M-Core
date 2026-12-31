import ATK.BSDEllipticReductionCollision20261230
namespace ATK.BSDTamagawaSecantPrecision
open WeierstrassCurve WeierstrassCurve.Affine
open ATK.BSDEllipticReductionCollision
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ) (W : Affine F)
private theorem v_mul_lt {a b : F} {ρ : Γ} (ha : v a < ρ) (hb : v b ≤ 1) :
    v (a*b) < ρ := by
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hb).trans_lt ha

theorem quotient_nonintegral_precision {a b : F} (h : v b < v a)
    (hb : b ≠ 0) : 1 < v (a/b) := by
  rw [v.map_div,lt_div_iff₀ ((v.pos_iff).2 hb),one_mul]
  exact h

variable [DecidableEq F]

/-- Distinct-x same-reduction at the given precision points yield a nonintegral slope for subtraction.
The two full coordinates are retained; at least one partial meets the precision threshold. -/
theorem secant_nonintegral_at_precision {x₁ x₂ y₁ y₂ : F} {ρ : Γ} (hρ : 0 < ρ)
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (ha1 : v W.a₁ ≤ 1) (ha2 : v W.a₂ ≤ 1)
    (hx1 : v x₁ ≤ 1) (hx2 : v x₂ ≤ 1)
    (hx : x₁ ≠ x₂) (hdx : v (x₂-x₁) < ρ) (hdy : v (y₂-y₁) < ρ)
    (hunit : ρ ≤ v (2*y₁+W.a₁*x₁+W.a₃) ∨
      ρ ≤ v (3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁)) :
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
  · have hu : ρ ≤ v u := by
      have he : u-(2*y₁+W.a₁*x₁+W.a₃) = (y₂-y₁)+(x₂-x₁)*W.a₁ := by
        unfold u
        ring
      have hh : v (u-(2*y₁+W.a₁*x₁+W.a₃)) < v (2*y₁+W.a₁*x₁+W.a₃) := by
        rw [he]
        exact (v.map_add_lt hdy (v_mul_lt v hdx ha1)).trans_le hy
      rw [v.map_eq_of_sub_lt hh]
      exact hy
    exact quotient_nonintegral_precision v (hdx.trans_le hu) (sub_ne_zero.mpr hx.symm)
  · have hz' : ρ ≤ v z := by
      have he : z-(3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) =
        (x₂-x₁)*(x₂+x₁+x₁+W.a₂) := by
        unfold z
        ring
      have hh : v (z-(3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁)) <
          v (3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) := by
        rw [he]
        exact (v_mul_lt v hdx (v.map_add_le (v.map_add_le (v.map_add_le hx2 hx1) hx1) ha2)).trans_le hz
      rw [v.map_eq_of_sub_lt hh]
      exact hz
    have hzn : z ≠ 0 := by
      intro h0
      rw [h0,map_zero] at hz'
      exact (not_le_of_gt hρ) hz'
    have hyn : y₂-y₁ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hid
      exact (mul_ne_zero (sub_ne_zero.mpr hx.symm) hzn) hid.symm
    have he : u/(x₂-x₁)=z/(y₂-y₁) := by
      apply (div_eq_div_iff (sub_ne_zero.mpr hx.symm) hyn).2
      simpa [mul_comm] using hid
    rw [he]
    exact quotient_nonintegral_precision v (hdy.trans_le hz') hyn


#print axioms secant_nonintegral_at_precision
end ATK.BSDTamagawaSecantPrecision
