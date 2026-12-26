import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set intervalIntegral
namespace ExactD3

/-- The reciprocal square is below its chord on every positive segment. -/
theorem inv_sq_chord (l r u : ℝ) (hl : 0 < l) (hr : 0 < r)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    1 / ((1-u)*l+u*r)^2 ≤ (1-u)/l^2+u/r^2 := by
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr hu1
  have hx : 0 < (1-u)*l+u*r := by
    rcases eq_or_lt_of_le hu with he | hp
    · subst u; simpa using hl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu' hl.le) (mul_pos hp hr)
  have hrec : 1/((1-u)*l+u*r) ≤ (1-u)/l+u/r := by
    apply (div_le_iff₀ hx).2
    have h : 0 ≤ u*(1-u)*(r-l)^2/(l*r) := by positivity
    calc
      1 ≤ 1 + u*(1-u)*(r-l)^2/(l*r) := by linarith
      _ = ((1-u)/l+u/r)*((1-u)*l+u*r) := by
        field_simp
        ring
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/((1-u)*l+u*r)) hrec 2
  calc
    1 / ((1-u)*l+u*r)^2 = (1/((1-u)*l+u*r))^2 := by rw [div_pow, one_pow]
    _ ≤ ((1-u)/l+u/r)^2 := hsq
    _ ≤ (1-u)/l^2+u/r^2 := by
      have hh : 0 ≤ u*(1-u)*(1/l-1/r)^2 := by positivity
      nlinarith [show (1-u)/l^2+u/r^2-((1-u)/l+u/r)^2 = u*(1-u)*(1/l-1/r)^2 by ring]

/-- The two exact polynomial moments used by the rational certificate. -/
theorem moment_left (a d : ℝ) :
    (∫ u in (0:ℝ)..1, (a+d*u)^2*(1-u)) = a^2/2+a*d/3+d^2/12 := by
  let F : ℝ → ℝ := fun u => a^2*u+(2*a*d-a^2)*u^2/2+(d^2-2*a*d)*u^3/3-d^2*u^4/4
  have hF : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt F ((a+d*x)^2*(1-x)) x := by
    intro x hx
    dsimp [F]
    convert ((((hasDerivAt_id x).const_mul (a^2)).add
      (((hasDerivAt_id x).pow 2).const_mul (2*a*d-a^2) |>.div_const 2)).add
      (((hasDerivAt_id x).pow 3).const_mul (d^2-2*a*d) |>.div_const 3)).sub
      (((hasDerivAt_id x).pow 4).const_mul (d^2) |>.div_const 4) using 1
    · funext y; simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq] <;> ring
    · simp only [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((show Continuous _ from by fun_prop).intervalIntegrable _ _)]
  simp [F] <;> ring

theorem moment_right (a d : ℝ) :
    (∫ u in (0:ℝ)..1, (a+d*u)^2*u) = a^2/2+2*a*d/3+d^2/4 := by
  let F : ℝ → ℝ := fun u => a^2*u^2/2+2*a*d*u^3/3+d^2*u^4/4
  have hF : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt F ((a+d*x)^2*x) x := by
    intro x hx
    dsimp [F]
    convert ((((hasDerivAt_id x).pow 2).const_mul (a^2) |>.div_const 2).add
      (((hasDerivAt_id x).pow 3).const_mul (2*a*d) |>.div_const 3)).add
      (((hasDerivAt_id x).pow 4).const_mul (d^2) |>.div_const 4) using 1
    · funext y; simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq] <;> ring
    · simp only [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((show Continuous _ from by fun_prop).intervalIntegrable _ _)]
  simp [F] <;> ring

/-- Certified analytic upper bound over one normalized cell. -/
theorem normalized_cell_upper (l r a d : ℝ) (hl : 0 < l) (hr : 0 < r) :
    (∫ u in (0:ℝ)..1, (a+d*u)^2 / ((1-u)*l+u*r)^2)
      ≤ (a^2/2+a*d/3+d^2/12)/l^2 + (a^2/2+2*a*d/3+d^2/4)/r^2 := by
  have hpos : ∀ x ∈ uIcc (0:ℝ) 1, 0 < (1-x)*l+x*r := by
    intro x hx; rw [uIcc_of_le zero_le_one] at hx
    rcases eq_or_lt_of_le hx.1 with he | hp
    · subst x; simpa using hl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx.2) hl.le) (mul_pos hp hr)
  have hcont : ContinuousOn (fun u : ℝ => (a+d*u)^2 / ((1-u)*l+u*r)^2) (uIcc 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx; exact pow_ne_zero 2 (hpos x hx).ne'
  have hupper : Continuous (fun u : ℝ => (a+d*u)^2*((1-u)/l^2+u/r^2)) := by fun_prop
  calc
    _ ≤ ∫ u in (0:ℝ)..1, (a+d*u)^2*((1-u)/l^2+u/r^2) := by
      apply intervalIntegral.integral_mono_on zero_le_one hcont.intervalIntegrable (hupper.intervalIntegrable 0 1)
      intro u hu
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left (inv_sq_chord l r u hl hr hu.1 hu.2) (sq_nonneg _)
    _ = _ := by
      have he : (fun u : ℝ => (a+d*u)^2*((1-u)/l^2+u/r^2)) =
          fun u => ((a+d*u)^2*(1-u))/l^2 + ((a+d*u)^2*u)/r^2 := by
        funext u; ring
      rw [he, intervalIntegral.integral_add ((show Continuous _ from by fun_prop).intervalIntegrable _ _) ((show Continuous _ from by fun_prop).intervalIntegrable _ _)]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_div, moment_left, moment_right]
#print axioms inv_sq_chord
#print axioms moment_left
#print axioms moment_right
#print axioms normalized_cell_upper
end ExactD3
