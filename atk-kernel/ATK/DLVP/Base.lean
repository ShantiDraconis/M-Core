import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Região de de la Vallée Poussin, etapa 1: 3–4–1 da derivada logarítmica e cota do polo

Prova direta no pino 4.35 (escolha do usuário em 29/12/2026).

* `tres_quatro_um`: `0 ≤ 3 Re L(Λ, σ) + 4 Re L(Λ, σ+it) + Re L(Λ, σ+2it)` para `σ > 1`, com
  `L(Λ, s) = −ζ′/ζ(s)` (`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`); termo a termo,
  `3 + 4 Re w + Re w² = 2(1 + Re w)² ≥ 0` com `w = n^{−it}`.
* `polo`: existe `C` com `Re(−ζ′/ζ(σ)) ≤ 1/(σ−1) + C` para `1 < σ ≤ 2`, porque
  `−ζ′/ζ = −F′/F + 1/(s−1)` com `F(s) = (s−1)ζ(s)` inteira e sem zero em `[1, 2]`.

Próximas etapas: lema de Landau (Borel–Carathéodory e Jensen da Mathlib), cotas de `−Re ζ′/ζ`
perto de `1+it` com e sem o zero, e a região `Re s ≥ 1 − c/log(|t|+3)`.
-/

open Complex ArithmeticFunction LSeries DirichletCharacter

namespace ATK.DLVP


/-- `3 + 4 Re w + Re w² = 2 (1 + Re w)²` para `‖w‖ = 1`. -/
theorem trig_unit {w : ℂ} (hw : ‖w‖ = 1) : 0 ≤ 3 + 4 * w.re + (w ^ 2).re := by
  have h : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w; rw [hw, Complex.normSq_apply] at this; nlinarith
  have : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [sq, Complex.mul_re]
  rw [this]; nlinarith [sq_nonneg (1 + w.re)]

/-- O termo de `L Λ` em `σ + k t i`. -/
theorem termo (n : ℕ) (hn : n ≠ 0) (σ t : ℝ) (k : ℕ) :
    term (fun n => (Λ n : ℂ)) ((σ : ℂ) + k * t * I) n =
      ((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(t * I))) ^ k := by
  rw [term_of_ne_zero hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_eq_mul_inv, ← Complex.cpow_neg, neg_add, Complex.cpow_add _ _ hn',
    show -((k : ℂ) * t * I) = k * (-(t * I)) by ring, Complex.cpow_nat_mul]
  push_cast
  rw [Complex.ofReal_cpow hpos]; push_cast; ring

theorem norm_w (n : ℕ) (hn : n ≠ 0) (t : ℝ) : ‖(n : ℂ) ^ (-(t * I))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]; simp

/-- **3–4–1 para a série de Λ** (= `−ζ′/ζ` em `Re s > 1`). -/
theorem tres_quatro_um {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries (fun n => (Λ n : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (fun n => (Λ n : ℂ)) ((σ : ℂ) + t * I)).re +
      (LSeries (fun n => (Λ n : ℂ)) ((σ : ℂ) + 2 * t * I)).re := by
  have hs : ∀ k : ℕ, 1 < ((σ : ℂ) + k * t * I).re := fun k => by simpa using hσ
  have sm : ∀ k : ℕ, Summable (fun n => (term (fun n => (Λ n : ℂ)) ((σ : ℂ) + k * t * I) n).re) :=
    fun k => (Complex.reCLM.summable (LSeriesSummable_vonMangoldt (hs k)))
  have e0 : LSeries (fun n => (Λ n : ℂ)) (σ : ℂ) =
      LSeries (fun n => (Λ n : ℂ)) ((σ : ℂ) + (0 : ℕ) * t * I) := by simp
  have e1 : LSeries (fun n => (Λ n : ℂ)) ((σ : ℂ) + t * I) =
      LSeries (fun n => (Λ n : ℂ)) ((σ : ℂ) + (1 : ℕ) * t * I) := by simp
  have e2 : LSeries (fun n => (Λ n : ℂ)) ((σ : ℂ) + 2 * t * I) =
      LSeries (fun n => (Λ n : ℂ)) ((σ : ℂ) + (2 : ℕ) * t * I) := by push_cast; rfl
  rw [e0, e1, e2]
  simp only [LSeries]
  rw [Complex.re_tsum (LSeriesSummable_vonMangoldt (hs 0)),
    Complex.re_tsum (LSeriesSummable_vonMangoldt (hs 1)),
    Complex.re_tsum (LSeriesSummable_vonMangoldt (hs 2)),
    ← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add ((sm 0).mul_left 3) ((sm 1).mul_left 4),
    ← Summable.tsum_add (((sm 0).mul_left 3).add ((sm 1).mul_left 4)) (sm 2)]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term]
  · rw [termo n hn, termo n hn, termo n hn]
    set w := (n : ℂ) ^ (-(t * I))
    set r : ℝ := Λ n * (n : ℝ) ^ (-σ)
    have hr : 0 ≤ r := mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    simp only [Complex.re_ofReal_mul, pow_zero, pow_one, Complex.one_re]
    have := trig_unit (norm_w n hn t)
    nlinarith [mul_nonneg hr this]



/-- `−ζ′/ζ(s) = −F′/F(s) + 1/(s−1)` com `F(s) = (s−1) ζ(s)`, para `s ≠ 1` e `ζ(s) ≠ 0`. -/
theorem logDeriv_decomp {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s =
      -deriv (LFunctionTrivChar₁ 1) s / LFunctionTrivChar₁ 1 s + 1 / (s - 1) := by
  have hL : LFunctionTrivChar 1 = riemannZeta := by
    unfold LFunctionTrivChar; exact LFunction_modOne_eq
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs, LFunctionTrivChar₁,
    Function.update_of_ne hs, hL]
  field_simp
  ring

/-- **Cota do polo**: `Re(−ζ′/ζ(σ)) ≤ 1/(σ−1) + C` para `1 < σ ≤ 2`. -/
theorem polo : ∃ C : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta σ / riemannZeta σ).re ≤ 1 / (σ - 1) + C := by
  set K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Set.Icc 1 2
  have hK : IsCompact K := isCompact_Icc.image continuous_ofReal
  have hsub : K ⊆ {s | s = 1 ∨ LFunctionTrivChar 1 s ≠ 0} := by
    rintro _ ⟨x, ⟨hx1, -⟩, rfl⟩
    rcases eq_or_lt_of_le hx1 with h | h
    · left; simp [← h]
    · right
      have hL : LFunctionTrivChar 1 = riemannZeta := by
        unfold LFunctionTrivChar; exact LFunction_modOne_eq
      rw [hL]; exact riemannZeta_ne_zero_of_one_le_re (by simpa using h.le)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_neg_logDeriv_LFunctionTrivChar₁ 1).mono hsub)
  refine ⟨C, fun σ hσ hσ2 => ?_⟩
  have hs : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
  have hz : riemannZeta σ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simpa using hσ.le)
  rw [logDeriv_decomp hs hz, Complex.add_re]
  have h1 := hC σ ⟨σ, ⟨hσ.le, hσ2⟩, rfl⟩
  have h2 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_one,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [h2]
  linarith [Complex.re_le_norm (-deriv (LFunctionTrivChar₁ 1) σ / LFunctionTrivChar₁ 1 σ)]

end ATK.DLVP
