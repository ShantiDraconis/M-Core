import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

namespace ATK.BSDEllipticValuationComplement
open WeierstrassCurve
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) (W : WeierstrassCurve K)

/-- All five coefficients are integral for the actual valuation, not just
a discriminant bound. -/
structure IntegralCoefficients : Prop where
  a1 : v W.a₁ ≤ 1
  a2 : v W.a₂ ≤ 1
  a3 : v W.a₃ ≤ 1
  a4 : v W.a₄ ≤ 1
  a6 : v W.a₆ ≤ 1

private theorem rhs_dominant (hW : IntegralCoefficients v W)
    {x : K} (hx : 1 < v x) :
    v (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) = v x ^ 3 := by
  have h2 : v (W.a₂*x^2) ≤ v x^2 := by
    rw [v.map_mul,v.map_pow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hW.a2 zero_le
  have h4 : v (W.a₄*x) ≤ v x := by
    rw [v.map_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hW.a4 zero_le
  have hx2 : v x^2 < v x^3 := pow_lt_pow_right₀ hx (by decide)
  have hx1 : v x < v x^3 := by
    simpa only [pow_one] using pow_lt_pow_right₀ hx (show 1 < 3 by decide)
  have hx0 : 1 < v x^3 := by
    simpa only [pow_zero] using pow_lt_pow_right₀ hx (show 0 < 3 by decide)
  rw [v.map_add_eq_of_lt_left, v.map_add_eq_of_lt_left, v.map_add_eq_of_lt_left, v.map_pow]
  · rw [v.map_pow]; exact h2.trans_lt hx2
  · rw [v.map_add_eq_of_lt_left, v.map_pow]
    · exact h4.trans_lt hx1
    · rw [v.map_pow]; exact h2.trans_lt hx2
  · rw [v.map_add_eq_of_lt_left, v.map_add_eq_of_lt_left, v.map_pow]
    · exact hW.a6.trans_lt hx0
    · rw [v.map_pow]; exact h2.trans_lt hx2
    · rw [v.map_add_eq_of_lt_left,v.map_pow]
      · exact h4.trans_lt hx1
      · rw [v.map_pow]; exact h2.trans_lt hx2

private theorem lhs_dominant (hW : IntegralCoefficients v W)
    {x y : K} (hyx : v x < v y) (hy : 1 < v y) :
    v (y^2 + W.a₁*x*y + W.a₃*y) = v y^2 := by
  have hxy : v (W.a₁*x*y) < v y^2 := by
    rw [v.map_mul,v.map_mul,pow_two]
    have h₁ : v W.a₁ * v x ≤ v x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hW.a1 zero_le
    have hy0 : 0 < v y := zero_lt_one.trans hy
    exact mul_lt_mul_of_pos_right (h₁.trans_lt hyx) hy0
  have h3 : v (W.a₃*y) < v y^2 := by
    rw [v.map_mul,pow_two]
    have h₁ : v W.a₃ < v y := hW.a3.trans_lt hy
    exact mul_lt_mul_of_pos_right h₁ (zero_lt_one.trans hy)
  rw [v.map_add_eq_of_lt_left, v.map_add_eq_of_lt_left,v.map_pow]
  · rw [v.map_pow]; exact hxy
  · rw [v.map_add_eq_of_lt_left,v.map_pow]
    · exact h3
    · rw [v.map_pow]; exact hxy

/-- The complement of the integral affine chart is rigid: the cubic balance
forces the second coordinate to be larger and fixes its valuation. -/
theorem nonintegral_balance (hW : IntegralCoefficients v W)
    {x y : K} (h : W.toAffine.Equation x y) (hx : 1 < v x) :
    v x < v y ∧ v y^2 = v x^3 := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).mp h
  change y^2 + W.a₁*x*y + W.a₃*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ at he
  have hr := rhs_dominant v W hW hx
  have hyx : v x < v y := by
    by_contra! hle
    have h1 : v (y^2) ≤ v x^2 := by rw [v.map_pow]; exact pow_le_pow_left₀ zero_le hle _
    have h2 : v (W.a₁*x*y) ≤ v x^2 := by
      rw [v.map_mul,v.map_mul,pow_two]
      have h₁ : v W.a₁*v x ≤ v x := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hW.a1 zero_le
      exact mul_le_mul h₁ hle zero_le zero_le
    have h3 : v (W.a₃*y) ≤ v x^2 := by
      rw [v.map_mul,pow_two]
      exact mul_le_mul (hW.a3.trans hx.le) hle zero_le zero_le
    have hl := v.map_add_le (v.map_add_le h1 h2) h3
    rw [he,hr] at hl
    exact (not_le_of_gt (pow_lt_pow_right₀ hx (show 2 < 3 by decide))) hl
  have hl := lhs_dominant v W hW hyx (hx.trans hyx)
  exact ⟨hyx,hl.symm.trans ((congrArg v he).trans hr)⟩

/-- No loss at the affine/projective boundary: integral x iff integral y,
for an actual point of an integral Weierstrass equation. -/
theorem integral_coordinate_iff (hW : IntegralCoefficients v W)
    {x y : K} (h : W.toAffine.Equation x y) : v x ≤ 1 ↔ v y ≤ 1 := by
  constructor
  · intro hx
    by_contra! hy
    have he := (WeierstrassCurve.Affine.equation_iff _ _).mp h
    change y^2 + W.a₁*x*y + W.a₃*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ at he
    have hl := lhs_dominant v W hW (hx.trans_lt hy) hy
    have h1 : v (x^3) ≤ 1 := by rw [v.map_pow]; exact pow_le_one₀ zero_le hx
    have h2 : v (W.a₂*x^2) ≤ 1 := by
      rw [v.map_mul,v.map_pow]
      exact mul_le_one₀ hW.a2 zero_le (pow_le_one₀ zero_le hx)
    have h4 : v (W.a₄*x) ≤ 1 := by
      rw [v.map_mul]; exact mul_le_one₀ hW.a4 zero_le hx
    have hr := v.map_add_le (v.map_add_le (v.map_add_le h1 h2) h4) hW.a6
    rw [← he,hl] at hr
    exact (not_le_of_gt (one_lt_pow₀ hy (by decide : 2 ≠ 0))) hr
  · intro hy
    by_contra! hx
    exact (not_le_of_gt ((nonintegral_balance v W hW h hx).1.trans' hx)) hy

/-- Exact multiplicative valuations of the local coordinates t=-x/y and
s=-1/y. The boundary carries the full rigid cubic balance. -/
theorem infinity_chart_valuations (hW : IntegralCoefficients v W)
    {x y : K} (h : W.toAffine.Equation x y) (hx : 1 < v x) :
    v (-x/y) < 1 ∧ v (-1/y) < 1 ∧
    v (-x/y)^2 = (v x)⁻¹ ∧ v (-1/y) = v (-x/y)^3 := by
  obtain ⟨hyx,hbal⟩ := nonintegral_balance v W hW h hx
  have hy : 1 < v y := hx.trans hyx
  have hxn : v x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hyn : v y ≠ 0 := (zero_lt_one.trans hy).ne'
  simp only [v.map_div,v.map_neg,v.map_one]
  refine ⟨(div_lt_one₀ (zero_lt_one.trans hy)).mpr hyx,
      (div_lt_one₀ (zero_lt_one.trans hy)).mpr hy,?_,?_⟩
  · rw [div_pow,hbal,show v x^3 = v x^2*v x by rw [pow_succ],
      div_mul_eq_div_div,div_self (pow_ne_zero _ hxn),one_div]
  · rw [div_pow,← hbal,show v y^3 = v y^2*v y by rw [pow_succ],
      div_mul_eq_div_div,div_self (pow_ne_zero _ hyn)]

/-- Residual factor in the local chart, retaining each coefficient. -/
def chartTail (t s : K) : K :=
  W.a₁*t + W.a₂*t^2 + W.a₃*s + W.a₄*t*s + W.a₆*s^2

theorem chartTail_subunit (hW : IntegralCoefficients v W) {t s : K}
    (ht : v t < 1) (hs : v s < 1) : v (chartTail W t s) < 1 := by
  apply v.map_add_lt
  · apply v.map_add_lt
    · apply v.map_add_lt
      · apply v.map_add_lt
        · rw [v.map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hW.a1 zero_le ht
        · rw [v.map_mul,v.map_pow]
          exact mul_lt_one_of_nonneg_of_lt_one_right hW.a2 zero_le (pow_lt_one₀ zero_le ht (by decide))
      · rw [v.map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hW.a3 zero_le hs
    · rw [v.map_mul,v.map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (mul_le_one₀ hW.a4 zero_le ht.le) zero_le hs
  · rw [v.map_mul,v.map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_right hW.a6 zero_le (pow_lt_one₀ zero_le hs (by decide))

theorem local_chart_exact {x y : K} (h : W.toAffine.Equation x y) (hy : y ≠ 0) :
    let t := -x/y
    let s := -1/y
    s = t^3 + s * chartTail W t s := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).mp h
  change y^2 + W.a₁*x*y + W.a₃*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ at he
  dsimp
  unfold chartTail
  field_simp [hy]
  linear_combination -he

/-- The chart residue is genuinely smaller than the leading term: it is
not replaced by a zero. This is a valuation strict inequality. -/
theorem local_chart_residual_lt (hW : IntegralCoefficients v W) {t s : K}
    (ht : v t < 1) (hs : v s < 1) (hsn : v s ≠ 0)
    (he : s = t^3 + s * chartTail W t s) :
    v (s-t^3) < v s := by
  have h : s - t^3 = s * chartTail W t s := by linear_combination he
  rw [h,v.map_mul]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (chartTail_subunit v W hW ht hs) (zero_lt_iff.mpr hsn)

/-- Local chart determination is unique within the subunit residual domain,
without assuming a formal group law or completeness of the valued field. -/
theorem local_chart_unique (hW : IntegralCoefficients v W) {t s u : K}
    (ht : v t < 1) (hs : v s < 1) (hu : v u < 1)
    (he : s = t^3 + s * chartTail W t s)
    (hf : u = t^3 + u * chartTail W t u) : s = u := by
  let b := W.a₁*t+W.a₂*t^2+W.a₃*(s+u)+W.a₄*t*(s+u)+W.a₆*(s^2+s*u+u^2)
  have hsu : v (s+u) < 1 := v.map_add_lt hs hu
  have hsu2 : v (s^2+s*u+u^2) < 1 := by
    apply v.map_add_lt
    · apply v.map_add_lt
      · rw [v.map_pow]; exact pow_lt_one₀ zero_le hs (by decide)
      · rw [v.map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hs.le zero_le hu
    · rw [v.map_pow]; exact pow_lt_one₀ zero_le hu (by decide)
  have hb : v b < 1 := by
    dsimp [b]
    apply v.map_add_lt
    · apply v.map_add_lt
      · apply v.map_add_lt
        · apply v.map_add_lt
          · rw [v.map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hW.a1 zero_le ht
          · rw [v.map_mul,v.map_pow]
            exact mul_lt_one_of_nonneg_of_lt_one_right hW.a2 zero_le (pow_lt_one₀ zero_le ht (by decide))
        · rw [v.map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hW.a3 zero_le hsu
      · rw [v.map_mul,v.map_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right (mul_le_one₀ hW.a4 zero_le ht.le) zero_le hsu
    · rw [v.map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hW.a6 zero_le hsu2
  have hb1 : 1-b ≠ 0 := by
    intro h
    have hh : b = 1 := by linear_combination -h
    rw [hh,v.map_one] at hb
    exact (lt_irrefl _) hb
  have hprod : (s-u)*(1-b)=0 := by
    dsimp [b]
    unfold chartTail at he hf
    linear_combination he - hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hb1)

theorem local_chart_balance (hW : IntegralCoefficients v W) {t s : K}
    (ht : v t < 1) (hs : v s < 1)
    (he : s = t^3 + s * chartTail W t s) : v s = v t^3 := by
  have hunit : v (1-chartTail W t s) = 1 := by
    rw [v.map_sub_eq_of_lt_left]
    · exact v.map_one
    · rw [v.map_one]; exact chartTail_subunit v W hW ht hs
  have h : s*(1-chartTail W t s) = t^3 := by linear_combination he
  have hv := congrArg v h
  rwa [v.map_mul,hunit,mul_one,v.map_pow] at hv

/-- Polynomial divided-difference identity in the *integral* chart.
The two independent differences are retained, rather than dividing by
a possibly vanishing coordinate difference. -/
def chartDifferenceA (t u r : K) : K :=
  t^2+t*u+u^2+W.a₁*r+W.a₂*(t+u)*r+W.a₄*r^2
def chartDifferenceB (t s r : K) : K :=
  W.a₁*t+W.a₂*t^2+W.a₃*(s+r)+W.a₄*t*(s+r)+W.a₆*(s^2+s*r+r^2)

theorem chart_difference_identity {t u s r : K}
    (he : s = t^3 + s * chartTail W t s)
    (hf : r = u^3 + r * chartTail W u r) :
    (s-r)*(1-chartDifferenceB W t s r) =
      (t-u)*chartDifferenceA W t u r := by
  unfold chartDifferenceB chartDifferenceA
  unfold chartTail at he hf
  linear_combination he - hf

theorem chartDifferenceB_subunit (hW : IntegralCoefficients v W) {t s r : K}
    (ht : v t < 1) (hs : v s < 1) (hr : v r < 1) :
    v (chartDifferenceB W t s r) < 1 := by
  have hsr : v (s+r) < 1 := v.map_add_lt hs hr
  have hsr2 : v (s^2+s*r+r^2) < 1 := by
    apply v.map_add_lt
    · apply v.map_add_lt
      · rw [v.map_pow]; exact pow_lt_one₀ zero_le hs (by decide)
      · rw [v.map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hs.le zero_le hr
    · rw [v.map_pow]; exact pow_lt_one₀ zero_le hr (by decide)
  unfold chartDifferenceB
  apply v.map_add_lt
  · apply v.map_add_lt
    · apply v.map_add_lt
      · apply v.map_add_lt
        · rw [v.map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hW.a1 zero_le ht
        · rw [v.map_mul,v.map_pow]
          exact mul_lt_one_of_nonneg_of_lt_one_right hW.a2 zero_le (pow_lt_one₀ zero_le ht (by decide))
      · rw [v.map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hW.a3 zero_le hsr
    · rw [v.map_mul,v.map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (mul_le_one₀ hW.a4 zero_le ht.le) zero_le hsr
  · rw [v.map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hW.a6 zero_le hsr2

theorem chartDifferenceA_bound (hW : IntegralCoefficients v W) {t u r : K} {ρ : Γ}
    (hρ : ρ ≤ 1) (ht : v t ≤ ρ) (hu : v u ≤ ρ) (hr : v r ≤ ρ^3) :
    v (chartDifferenceA W t u r) ≤ ρ^2 := by
  have hr2 : v r ≤ ρ^2 := hr.trans (show ρ^3 ≤ ρ^2 by rw [pow_succ]; exact mul_le_of_le_one_right zero_le hρ)
  have hρ2 : ρ^2 ≤ 1 := pow_le_one₀ zero_le hρ
  have htu : v (t+u) ≤ ρ := v.map_add_le ht hu
  unfold chartDifferenceA
  apply v.map_add_le
  · apply v.map_add_le
    · apply v.map_add_le
      · apply v.map_add_le
        · apply v.map_add_le
          · rw [v.map_pow]; exact pow_le_pow_left₀ zero_le ht _
          · rw [v.map_mul,pow_two]; exact mul_le_mul ht hu zero_le zero_le
        · rw [v.map_pow]; exact pow_le_pow_left₀ zero_le hu _
      · rw [v.map_mul]; exact (mul_le_of_le_one_left zero_le hW.a1).trans hr2
    · rw [v.map_mul, v.map_mul]
      exact (mul_le_of_le_one_left zero_le
        (mul_le_one₀ hW.a2 zero_le (htu.trans hρ))).trans hr2
  · rw [v.map_mul,v.map_pow]
    exact (mul_le_of_le_one_left zero_le hW.a4).trans
      ((pow_le_pow_left₀ zero_le hr2 _).trans
        (by rw [pow_two]; exact mul_le_of_le_one_right zero_le hρ2))

/-- Quantified contraction of actual local Weierstrass charts: a secant in
the (t,s) chart loses at least two powers of the common radius, even when
the parameter difference is infinitesimal or exactly zero. -/
theorem chart_secant_contraction (hW : IntegralCoefficients v W)
    {t u s r : K} {ρ : Γ} (hρ : ρ < 1) (ht : v t ≤ ρ) (hu : v u ≤ ρ)
    (hs : v s < 1) (hr : v r < 1)
    (he : s = t^3 + s * chartTail W t s)
    (hf : r = u^3 + r * chartTail W u r) :
    v (s-r) ≤ v (t-u) * ρ^2 := by
  have hr3 : v r ≤ ρ^3 := by
    rw [local_chart_balance v W hW (hu.trans_lt hρ) hr hf]
    exact pow_le_pow_left₀ zero_le hu _
  have hb : v (1-chartDifferenceB W t s r) = 1 := by
    rw [v.map_sub_eq_of_lt_left]
    · exact v.map_one
    · rw [v.map_one]; exact chartDifferenceB_subunit v W hW (ht.trans_lt hρ) hs hr
  have h := congrArg v (chart_difference_identity W he hf)
  rw [v.map_mul,hb,mul_one,v.map_mul] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (chartDifferenceA_bound v W hW hρ.le ht hu hr3) zero_le

theorem chart_secant_slope (hW : IntegralCoefficients v W)
    {t u s r : K} {ρ : Γ} (hρ : ρ < 1) (ht : v t ≤ ρ) (hu : v u ≤ ρ)
    (hs : v s < 1) (hr : v r < 1) (htu : t ≠ u)
    (he : s = t^3 + s * chartTail W t s)
    (hf : r = u^3 + r * chartTail W u r) :
    v ((s-r)/(t-u)) ≤ ρ^2 := by
  rw [v.map_div,div_le_iff₀]
  · simpa only [mul_comm] using chart_secant_contraction v W hW hρ ht hu hs hr he hf
  · exact zero_lt_iff.mpr ((map_ne_zero v).mpr (sub_ne_zero.mpr htu))

#print axioms local_chart_balance
#print axioms chart_difference_identity
#print axioms chartDifferenceB_subunit
#print axioms chartDifferenceA_bound
#print axioms chart_secant_contraction
#print axioms chart_secant_slope
#print axioms chartTail_subunit
#print axioms local_chart_exact
#print axioms local_chart_residual_lt
#print axioms local_chart_unique
#print axioms rhs_dominant
#print axioms lhs_dominant
#print axioms nonintegral_balance
#print axioms integral_coordinate_iff
#print axioms infinity_chart_valuations
end ATK.BSDEllipticValuationComplement
