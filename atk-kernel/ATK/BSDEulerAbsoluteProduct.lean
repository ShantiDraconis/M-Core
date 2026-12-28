import ATK.BSDEulerSpectralEquivalence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Absolute convergence of the good-prime Euler factors from the
reciprocal-root Hasse bounds, with an explicit summable majorant. -/
noncomputable section
namespace ATK.BSDEulerAbsoluteProduct
open ATK.BSDEulerReciprocalRoots

theorem inverse_perturbation_bound (u : ℂ) (hu : ‖u‖ ≤ 1/2) :
    ‖(1-u)⁻¹-1‖ ≤ 2*‖u‖ := by
  have hl : 1-‖u‖ ≤ ‖(1-u : ℂ)‖ := by simpa using norm_sub_norm_le (1:ℂ) u
  have hn : 0 < ‖(1-u : ℂ)‖ := by linarith
  have hne : (1-u : ℂ) ≠ 0 := norm_ne_zero_iff.mp hn.ne'
  have hh : (1-u)⁻¹-1 = u/(1-u) := by field_simp [hne]; ring
  rw [hh,norm_div]
  apply (div_le_iff₀ hn).mpr
  have hx : (1:ℝ) ≤ 2*‖(1-u : ℂ)‖ := by linarith
  nlinarith [mul_nonneg (norm_nonneg u) (sub_nonneg.mpr hx)]

variable (a : {n : ℕ // Nat.Prime n} → ℝ) (s : ℂ)
def primeAlpha (p : {n : ℕ // Nat.Prime n}) : ℂ :=
    alpha (a p) (p.1 : ℝ) * ((p.1 : ℝ) : ℂ)^(-s)
def primeBeta (p : {n : ℕ // Nat.Prime n}) : ℂ :=
    beta (a p) (p.1 : ℝ) * ((p.1 : ℝ) : ℂ)^(-s)

theorem alpha_norm (h : ∀ p, (a p)^2 ≤ 4*(p.1:ℝ)) (p : {n : ℕ // Nat.Prime n}) :
    ‖primeAlpha a s p‖ = (p.1:ℝ)^(1/2-s.re) := by
  have hp : 0 < (p.1:ℝ) := by exact_mod_cast p.2.pos
  unfold primeAlpha
  rw [norm_mul,(norms _ _ (h p)).1, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp, Complex.neg_re, sub_eq_add_neg]

theorem beta_norm (h : ∀ p, (a p)^2 ≤ 4*(p.1:ℝ)) (p : {n : ℕ // Nat.Prime n}) :
    ‖primeBeta a s p‖ = (p.1:ℝ)^(1/2-s.re) := by
  have hp : 0 < (p.1:ℝ) := by exact_mod_cast p.2.pos
  unfold primeBeta
  rw [norm_mul,(norms _ _ (h p)).2, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp, Complex.neg_re, sub_eq_add_neg]

theorem prime_rpow_le_half (s : ℂ) (hs : 3/2 < s.re)
    (p : {n : ℕ // Nat.Prime n}) : (p.1:ℝ)^(1/2-s.re) ≤ 1/2 := by
  have hp : (2:ℝ) ≤ (p.1:ℝ) := by exact_mod_cast p.2.two_le
  calc (p.1:ℝ)^(1/2-s.re) ≤ (p.1:ℝ)^(-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ (2:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp (by norm_num)
    _ = 1/2 := by rw [Real.rpow_neg_one]; norm_num

theorem majorant_summable (s : ℂ) (hs : 3/2 < s.re) :
    Summable (fun p : {n : ℕ // Nat.Prime n} => 2*(p.1:ℝ)^(1/2-s.re)) := by
  exact ((Real.summable_nat_rpow.mpr (show 1/2-s.re < -1 by linarith)).mul_left 2).subtype _

theorem alpha_inverse_summable (hs : 3/2 < s.re)
    (h : ∀ p, (a p)^2 ≤ 4*(p.1:ℝ)) :
    Summable (fun p : {n : ℕ // Nat.Prime n} => ‖(1-primeAlpha a s p)⁻¹-1‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (majorant_summable s hs)
  intro p
  have hp := prime_rpow_le_half s hs p
  have hm := alpha_norm a s h p
  have hh := inverse_perturbation_bound (primeAlpha a s p) (by rw [hm]; exact hp)
  simpa [hm] using hh

theorem beta_inverse_summable (hs : 3/2 < s.re)
    (h : ∀ p, (a p)^2 ≤ 4*(p.1:ℝ)) :
    Summable (fun p : {n : ℕ // Nat.Prime n} => ‖(1-primeBeta a s p)⁻¹-1‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (majorant_summable s hs)
  intro p
  have hp := prime_rpow_le_half s hs p
  have hm := beta_norm a s h p
  have hh := inverse_perturbation_bound (primeBeta a s p) (by rw [hm]; exact hp)
  simpa [hm] using hh

theorem reciprocal_euler_multipliable (hs : 3/2 < s.re)
    (h : ∀ p, (a p)^2 ≤ 4*(p.1:ℝ)) :
    Multipliable (fun p : {n : ℕ // Nat.Prime n} =>
      (1-primeAlpha a s p)⁻¹ * (1-primeBeta a s p)⁻¹) := by
  have ha := multipliable_one_add_of_summable (alpha_inverse_summable a s hs h)
  have hb := multipliable_one_add_of_summable (beta_inverse_summable a s hs h)
  have ha' : Multipliable (fun p : {n : ℕ // Nat.Prime n} => (1-primeAlpha a s p)⁻¹) := by
    convert ha using 1
    funext p
    ring
  have hb' : Multipliable (fun p : {n : ℕ // Nat.Prime n} => (1-primeBeta a s p)⁻¹) := by
    convert hb using 1
    funext p
    ring
  exact ha'.mul hb'


def eulerFactor (p : {n : ℕ // Nat.Prime n}) : ℂ :=
  (1-primeAlpha a s p)⁻¹ * (1-primeBeta a s p)⁻¹

theorem good_euler_error_bound (hs : 3/2 < s.re)
    (h : ∀ p, (a p)^2 ≤ 4*(p.1:ℝ)) (p : {n : ℕ // Nat.Prime n}) :
    ‖eulerFactor a s p-1‖ ≤ 6*(p.1:ℝ)^(1/2-s.re) := by
  let r := (p.1:ℝ)^(1/2-s.re)
  let A : ℂ := (1-primeAlpha a s p)⁻¹
  let B : ℂ := (1-primeBeta a s p)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrhalf : r ≤ 1/2 := prime_rpow_le_half s hs p
  have hA : ‖A-1‖ ≤ 2*r := by
    have h := alpha_norm a s h p
    simpa [A,r,h] using inverse_perturbation_bound (primeAlpha a s p) (by rw [h]; exact hrhalf)
  have hB : ‖B-1‖ ≤ 2*r := by
    have h := beta_norm a s h p
    simpa [B,r,h] using inverse_perturbation_bound (primeBeta a s p) (by rw [h]; exact hrhalf)
  have hnormB : ‖B‖ ≤ 2 := by
    have hb : ‖B‖ ≤ ‖B-1‖+1 := by
      calc ‖B‖ = ‖(B-1)+1‖ := by ring_nf
        _ ≤ ‖B-1‖+‖(1:ℂ)‖ := norm_add_le _ _
        _ = _ := by rw [norm_one]
    linarith
  change ‖A*B-1‖ ≤ 6*r
  calc
    ‖A*B-1‖ = ‖(A-1)*B+(B-1)‖ := by ring_nf
    _ ≤ ‖(A-1)*B‖+‖B-1‖ := norm_add_le _ _
    _ = ‖A-1‖*‖B‖+‖B-1‖ := by rw [norm_mul]
    _ ≤ (2*r)*2+2*r := add_le_add
      (mul_le_mul hA hnormB (norm_nonneg _) (by positivity)) hB
    _ = 6*r := by ring

theorem good_euler_abs_summable (hs : 3/2 < s.re)
    (h : ∀ p, (a p)^2 ≤ 4*(p.1:ℝ)) :
    Summable (fun p : {n : ℕ // Nat.Prime n} => ‖eulerFactor a s p-1‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (good_euler_error_bound a s hs h)
  exact ((Real.summable_nat_rpow.mpr (show 1/2-s.re < -1 by linarith)).mul_left 6).subtype _

/-- Finite bad-prime replacement preserves absolute summability.
The bad factors are arbitrary finite complex values; poles are excluded
separately if a nonvanishing analytic Euler product is required. -/
theorem euler_abs_summable_finite_bad (hs : 3/2 < s.re)
    (h : ∀ p, (a p)^2 ≤ 4*(p.1:ℝ))
    (f : {n : ℕ // Nat.Prime n} → ℂ)
    (bad : Finset {n : ℕ // Nat.Prime n})
    (hf : ∀ p ∉ bad, f p = eulerFactor a s p) :
    Summable (fun p => ‖f p-1‖) := by
  apply (good_euler_abs_summable a s hs h).congr_cofinite
  filter_upwards [bad.eventually_cofinite_notMem] with p hp
  exact congrArg (fun z : ℂ => ‖z-1‖) (hf p hp).symm

theorem euler_abs_multipliable_finite_bad (hs : 3/2 < s.re)
    (h : ∀ p, (a p)^2 ≤ 4*(p.1:ℝ))
    (f : {n : ℕ // Nat.Prime n} → ℂ)
    (bad : Finset {n : ℕ // Nat.Prime n})
    (hf : ∀ p ∉ bad, f p = eulerFactor a s p) : Multipliable f := by
  have H := multipliable_one_add_of_summable (euler_abs_summable_finite_bad a s hs h f bad hf)
  convert H using 1
  funext p
  ring

/-- D1 bsd-euler-bound: Hasse on every good prime, with a finite set
of bad-prime factors handled by finite modification. The summability
of the norms of the perturbations is the absolute convergence criterion. -/
theorem pilot_bsd_euler_bound (s : ℂ) (hs : 3/2 < s.re)
    (a : {n : ℕ // Nat.Prime n} → ℝ)
    (bad : Finset {n : ℕ // Nat.Prime n})
    (hHasse : ∀ p ∉ bad, |a p| ≤ 2*Real.sqrt (p.1:ℝ))
    (f : {n : ℕ // Nat.Prime n} → ℂ)
    (hf : ∀ p ∉ bad, f p =
       (1-(a p:ℂ)*((p.1:ℝ):ℂ)^(-s) +
         ((p.1:ℝ):ℂ)*(((p.1:ℝ):ℂ)^(-s))^2)⁻¹) :
    Summable (fun p => ‖f p-1‖) ∧ Multipliable f := by
  classical
  let b : {n : ℕ // Nat.Prime n} → ℝ := fun p => if p ∈ bad then 0 else a p
  have hB : ∀ p, (b p)^2 ≤ 4*(p.1:ℝ) := by
    intro p
    by_cases hp : p ∈ bad
    · simp [b,hp]
    · rw [show b p=a p by simp [b,hp]]
      have hh := pow_le_pow_left₀ (abs_nonneg (a p)) (hHasse p hp) 2
      rw [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg p.1)] at hh
      linarith
  have hF : ∀ p ∉ bad, f p = eulerFactor b s p := by
    intro p hp
    have hb : b p = a p := by simp [b,hp]
    rw [hf p hp, ← hb, local_factorization (b p) (p.1:ℝ) (hB p)]
    simp [eulerFactor,primeAlpha,primeBeta,mul_inv_rev,mul_comm]
  exact ⟨euler_abs_summable_finite_bad b s hs hB f bad hF,
    euler_abs_multipliable_finite_bad b s hs hB f bad hF⟩

end ATK.BSDEulerAbsoluteProduct
#print axioms ATK.BSDEulerAbsoluteProduct.inverse_perturbation_bound
#print axioms ATK.BSDEulerAbsoluteProduct.alpha_norm
#print axioms ATK.BSDEulerAbsoluteProduct.beta_norm
#print axioms ATK.BSDEulerAbsoluteProduct.prime_rpow_le_half
#print axioms ATK.BSDEulerAbsoluteProduct.majorant_summable
#print axioms ATK.BSDEulerAbsoluteProduct.alpha_inverse_summable
#print axioms ATK.BSDEulerAbsoluteProduct.beta_inverse_summable
#print axioms ATK.BSDEulerAbsoluteProduct.reciprocal_euler_multipliable

#print axioms ATK.BSDEulerAbsoluteProduct.good_euler_error_bound
#print axioms ATK.BSDEulerAbsoluteProduct.good_euler_abs_summable
#print axioms ATK.BSDEulerAbsoluteProduct.euler_abs_summable_finite_bad
#print axioms ATK.BSDEulerAbsoluteProduct.euler_abs_multipliable_finite_bad

#print axioms ATK.BSDEulerAbsoluteProduct.pilot_bsd_euler_bound
