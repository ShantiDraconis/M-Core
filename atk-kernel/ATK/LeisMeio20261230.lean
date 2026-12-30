import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import ATK.ZetaSimetria

/-!
# Leis que forçam o valor 1/2 (30/12/2026)

Cada teorema troca a constante por uma incógnita `c` e prova que a lei força `c = 1/2`,
ou registra o valor exato que a lei dá. Nada é importado de um enunciado.

1. Theta: `θ(t) = t^{-1/2} θ(1/t)` (soma de Poisson) e, se `θ(1/t) = t^c θ(t)` para todo
   `t > 0`, então `c = 1/2`.
2. Mellin–Plancherel: o passo que força é o peso, `e^{2cu} = e^{u}` para todo `u` dá
   `c = 1/2`. A identidade de Plancherel para a transformada de Mellin na linha `Re s = c`
   fica como obrigação (PROOF_REQUIRED), não como hipótese escondida.
3. `ζ(0) = -1/2` (Mathlib).
5. Coeficiente 1/2 dos zeros triviais na fórmula explícita:
   `Σ_{k≥1} y^k/(2k) = -½ log(1-y)` para `|y| < 1`, e em particular para `y = x^{-2}`, `x > 1`.
6. `Θ := sup {Re ρ : ρ ∈ Z}`. Com `Z` não vazio, `1/2 ≤ Θ ≤ 1`. A existência de um zero
   não trivial não está na Mathlib: entra como hipótese explícita `Z.Nonempty`
   (obrigação tipada, LURNI), não como fato.

O item 4 (`Γ(c) = √π`) foi retirado: `Γ` tem outra solução real em `(2, 3)`, logo não força
`c = 1/2`.
-/

open Real Complex Set

namespace ATK.LeisMeio

/-! ## Lema de unicidade do expoente -/

/-- Se `t^(c - 1/2) = 1` para todo `t > 0`, então `c = 1/2`. -/
theorem expoente_unico {c : ℝ} (h : ∀ t : ℝ, 0 < t → t ^ (c - 1 / 2) = 1) : c = 1 / 2 := by
  have h2 := h 2 (by norm_num)
  have hl : Real.log ((2 : ℝ) ^ (c - 1 / 2)) = 0 := by rw [h2, Real.log_one]
  rw [Real.log_rpow (by norm_num)] at hl
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rcases mul_eq_zero.mp hl with h0 | h0
  · linarith
  · exact absurd h0 hlog

/-! ## 1. Theta -/

/-- `θ(t) = Σ_{n ∈ ℤ} e^{-π t n²}`. -/
noncomputable def theta (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-π * t * (n : ℝ) ^ 2)

/-- Equação funcional pela soma de Poisson da Mathlib. -/
theorem theta_fe {t : ℝ} (ht : 0 < t) : theta t = 1 / t ^ (1 / 2 : ℝ) * theta (1 / t) := by
  unfold theta
  rw [Real.tsum_exp_neg_mul_int_sq ht]
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  ring

/-- Somabilidade, via o termo da theta de Jacobi em `τ = i t`. -/
theorem theta_summable {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => Real.exp (-π * t * (n : ℝ) ^ 2) := by
  have hs : Summable fun n : ℤ => jacobiTheta₂_term n 0 ((t : ℂ) * Complex.I) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by simpa using ht)
  have heq : (fun n : ℤ => ((Real.exp (-π * t * (n : ℝ) ^ 2) : ℝ) : ℂ)) =
      fun n : ℤ => jacobiTheta₂_term n 0 ((t : ℂ) * Complex.I) := by
    funext n
    simp only [jacobiTheta₂_term, mul_zero, zero_add, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (-(π : ℂ) * (t : ℂ) * (n : ℂ) ^ 2) * Complex.I_sq
  rw [← heq] at hs
  exact Complex.summable_ofReal.mp hs

theorem theta_pos {t : ℝ} (ht : 0 < t) : 0 < theta t :=
  (theta_summable ht).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- Se `θ(1/t) = t^c θ(t)` para todo `t > 0`, a lei força `c = 1/2`. -/
theorem theta_forca_meio {c : ℝ} (h : ∀ t : ℝ, 0 < t → theta (1 / t) = t ^ c * theta t) :
    c = 1 / 2 := by
  apply expoente_unico
  intro t ht
  have hθ := theta_pos ht
  have ha : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  have hfe := theta_fe ht
  rw [h t ht] at hfe
  have e : t ^ (1 / 2 : ℝ) * theta t = t ^ c * theta t := by
    conv_lhs => rw [hfe]
    rw [← mul_assoc, mul_one_div_cancel ha.ne', one_mul]
  have key : t ^ (1 / 2 : ℝ) = t ^ c := mul_right_cancel₀ hθ.ne' e
  rw [Real.rpow_sub ht, ← key, div_self ha.ne']

/-! ## 2. Mellin–Plancherel: o peso -/

/-- O passo que força: `e^{2cu} = e^{u}` para todo `u` dá `c = 1/2`. -/
theorem peso_forca_meio {c : ℝ} (h : ∀ u : ℝ, Real.exp (2 * c * u) = Real.exp u) :
    c = 1 / 2 := by
  have h1 := Real.exp_injective (h 1)
  linarith

/-! ## 3. ζ(0) -/

theorem zeta_zero : riemannZeta 0 = -1 / 2 := riemannZeta_zero

/-! ## 5. Coeficiente 1/2 dos zeros triviais -/

/-- `Σ_{k≥0} y^{k+1}/(k+1)/2 = -log(1-y)/2` para `|y| < 1`. -/
theorem triviais_meio {y : ℝ} (hy : |y| < 1) :
    HasSum (fun k : ℕ => y ^ (k + 1) / (k + 1) / 2) (-Real.log (1 - y) / 2) :=
  (Real.hasSum_pow_div_log_of_abs_lt_one hy).div_const 2

/-- Com `y = x^{-2}` e `x > 1`: a soma dos zeros triviais é `-½ log(1 - x^{-2})`. -/
theorem triviais_meio_x {x : ℝ} (hx : 1 < x) :
    HasSum (fun k : ℕ => ((x ^ 2)⁻¹) ^ (k + 1) / (k + 1) / 2)
      (-Real.log (1 - (x ^ 2)⁻¹) / 2) := by
  apply triviais_meio
  have h1 : 1 < x ^ 2 := by nlinarith
  rw [abs_of_pos (by positivity)]
  exact inv_lt_one_of_one_lt₀ h1

/-! ## 6. Θ ∈ [1/2, 1] -/

/-- `Θ := sup {Re ρ : ρ ∈ Z}`. -/
noncomputable def Theta : ℝ := sSup (Complex.re '' ATK.ZetaSimetria.Z)

theorem re_bdd : BddAbove (Complex.re '' ATK.ZetaSimetria.Z) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact hρ.2.2.le

theorem Theta_le_one (hne : ATK.ZetaSimetria.Z.Nonempty) : Theta ≤ 1 := by
  unfold Theta
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact hρ.2.2.le

theorem half_le_Theta (hne : ATK.ZetaSimetria.Z.Nonempty) : 1 / 2 ≤ Theta := by
  unfold Theta
  obtain ⟨ρ, hρ⟩ := hne
  have hρ' := ATK.ZetaSimetria.tensao_mem_Z hρ
  have hre : (ATK.ZetaSimetria.tensao ρ).re = 1 - ρ.re := ATK.ZetaSimetria.re_tensao ρ
  by_cases h : 1 / 2 ≤ ρ.re
  · exact h.trans (le_csSup re_bdd ⟨ρ, hρ, rfl⟩)
  · have : 1 / 2 ≤ (ATK.ZetaSimetria.tensao ρ).re := by rw [hre]; linarith
    exact this.trans (le_csSup re_bdd ⟨_, hρ', rfl⟩)

/-- Forma conjunta. `Z.Nonempty` é obrigação tipada: a Mathlib não prova que ζ tem
zero não trivial. -/
theorem Theta_mem (hne : ATK.ZetaSimetria.Z.Nonempty) : Theta ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  ⟨half_le_Theta hne, Theta_le_one hne⟩

end ATK.LeisMeio

#print axioms ATK.LeisMeio.theta_forca_meio
#print axioms ATK.LeisMeio.peso_forca_meio
#print axioms ATK.LeisMeio.zeta_zero
#print axioms ATK.LeisMeio.triviais_meio_x
#print axioms ATK.LeisMeio.Theta_mem
