import ATK.RHFaseRS20270101

-- Serve a: rh (cota de Gabcke). Tijolo 2: fator χ da equação funcional e ω² χ = 1 na reta crítica.

/-! # O fator `χ` e a fase: `ω(t)² · χ(½+it) = 1`

Com `χ(s) = Γℝ(1−s)/Γℝ(s)`, a equação funcional da Mathlib (`completedRiemannZeta_one_sub`) dá
`ζ(s) = χ(s) ζ(1−s)`. Na reta crítica, `1 − s = s̄`, logo `χ(½+it) = conj Γℝ / Γℝ` e `ω² χ = 1`, isto é,
`χ(½+it) = e^{−2iθ(t)}` sem ramo de `θ`.

É o passo que transforma as duas somas da equação funcional aproximada
`ζ(s) ≈ Σ n^{−s} + χ(s) Σ n^{s−1}` em `Z(t) ≈ 2·Re(ω Σ n^{−½−it})`, a soma principal de Riemann–Siegel.

* `zeta_eq_chi_mul_reta`: `ζ(½+it) = χ(½+it) · ζ(½−it)`.
* `omega_sq_mul_chi`: `ω(t)² · χ(½+it) = 1`.
* `omega_mul_chi_conj`: `ω(t) · χ(½+it) = conj ω(t)`.
-/

namespace ATK.RHChiRS
open Complex ATK.RHFaseRS
open scoped ComplexConjugate

noncomputable def chi (s : ℂ) : ℂ := Gammaℝ (1 - s) / Gammaℝ s

theorem um_menos_reta (t : ℝ) : (1 : ℂ) - (1 / 2 + t * I) = conj (1 / 2 + t * I) := by
  apply Complex.ext <;> simp; norm_num

theorem chi_reta (t : ℝ) : chi (1 / 2 + t * I) = conj (Gammaℝ (1 / 2 + t * I)) / Gammaℝ (1 / 2 + t * I) := by
  rw [chi, um_menos_reta, Gammaℝ_conj]

theorem zeta_eq_chi_mul_reta (t : ℝ) :
    riemannZeta (1 / 2 + t * I) = chi (1 / 2 + t * I) * riemannZeta (1 - (1 / 2 + t * I)) := by
  set s : ℂ := 1 / 2 + t * I with hs
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs] at this
  have hs1 : 1 - s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs] at this; norm_num at this
  have hg : Gammaℝ s ≠ 0 := gammaR_ne_zero t
  have hg1 : Gammaℝ (1 - s) ≠ 0 := by
    rw [hs, um_menos_reta, Gammaℝ_conj]; exact (map_ne_zero _).mpr hg
  rw [riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero hs1, completedRiemannZeta_one_sub, chi]
  field_simp

theorem omega_sq_mul_chi (t : ℝ) : omega t ^ 2 * chi (1 / 2 + t * I) = 1 := by
  have hg := gammaR_ne_zero t
  rw [omega, chi_reta]
  generalize Gammaℝ (1 / 2 + t * I) = G at hg ⊢
  have hn : ((‖G‖ : ℝ) : ℂ) ^ 2 = G * conj G := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hnz : ((‖G‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hg)
  have hc : conj G ≠ 0 := (map_ne_zero _).mpr hg
  rw [div_pow, hn]
  field_simp

theorem omega_mul_chi_conj (t : ℝ) : omega t * chi (1 / 2 + t * I) = conj (omega t) := by
  have hg := gammaR_ne_zero t
  rw [omega, chi_reta]
  generalize Gammaℝ (1 / 2 + t * I) = G at hg ⊢
  have hnz : ((‖G‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hg)
  rw [map_div₀, Complex.conj_ofReal]
  field_simp

#print axioms zeta_eq_chi_mul_reta
#print axioms omega_sq_mul_chi
#print axioms omega_mul_chi_conj
end ATK.RHChiRS
