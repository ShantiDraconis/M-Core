import Mathlib.NumberTheory.LSeries.HardyZ

-- Serve a: rh (cota de Gabcke). Primeiro tijolo: Z(t) = ω(t)·ζ(½+it), com ω = Γℝ/|Γℝ| unitário (sem ramo de θ).

/-! # Fase de Riemann–Siegel sem logaritmo: `Z(t) = ω(t) ζ(½ + it)`

A Mathlib do pino define `hardyZ t = Re Λ(½+it) / |Γℝ(½+it)|` e deixa como TODO a relação com a função θ de
Riemann–Siegel. Aqui a relação entra sem escolher ramo de `θ`: `ω(t) = Γℝ(½+it)/|Γℝ(½+it)|` faz o papel de
`e^{iθ(t)}`.

* `norm_omega`: `‖ω(t)‖ = 1`.
* `hardyZ_eq_omega_mul_zeta`: `(Z t : ℂ) = ω(t) · ζ(½ + it)`.
* `hardyZ_eq_re`: `Z t = Re(ω(t) ζ(½ + it))`.
* `termo_rs`: `n^{-(½+it)} = e^{-it log n}/√n` para `n ≥ 1` (a parcela que a soma principal de Riemann–Siegel usa).

É a base da forma sem ramo em que a cota de Gabcke está enunciada na outra frente (`GabckeBound`, RHRSBridge551).
Não prova a cota.
-/

namespace ATK.RHFaseRS
open Complex

noncomputable def omega (t : ℝ) : ℂ := Gammaℝ (1 / 2 + t * I) / (‖Gammaℝ (1 / 2 + t * I)‖ : ℂ)

theorem gammaR_ne_zero (t : ℝ) : Gammaℝ (1 / 2 + t * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp)

theorem norm_omega (t : ℝ) : ‖omega t‖ = 1 := by
  have h := gammaR_ne_zero t
  rw [omega, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr h)]

theorem hardyZ_eq_omega_mul_zeta (t : ℝ) :
    (hardyZ t : ℂ) = omega t * riemannZeta (1 / 2 + t * I) := by
  have hne : (1 : ℂ) / 2 + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hL : completedRiemannZeta (1 / 2 + t * I) =
      riemannZeta (1 / 2 + t * I) * Gammaℝ (1 / 2 + t * I) := by
    have hg := gammaR_ne_zero t
    grind [riemannZeta_def_of_ne_zero hne]
  rw [ofReal_hardyZ, hL, omega]
  ring

theorem hardyZ_eq_re (t : ℝ) : hardyZ t = (omega t * riemannZeta (1 / 2 + t * I)).re := by
  rw [← hardyZ_eq_omega_mul_zeta, Complex.ofReal_re]

theorem termo_rs (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(1 / 2 + t * I)) = Complex.exp (((-t * Real.log n : ℝ) : ℂ) * I) / (Real.sqrt n : ℂ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn'.le]
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hn'.le, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn'.ne'),
    ← Complex.exp_sub]
  · congr 1; push_cast; ring

#print axioms norm_omega
#print axioms hardyZ_eq_omega_mul_zeta
#print axioms hardyZ_eq_re
#print axioms termo_rs
end ATK.RHFaseRS
