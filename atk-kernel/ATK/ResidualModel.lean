import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# ATK — Residual exato, tolerância e operador de sinal (modelo condicional, 21/12/2026)

**Tudo aqui é do modelo condicional (`C = 100`, `θ = 24/25`), não do espectro de Riemann.**

* `E_k = 100·(576/625)^k`: `0 < E_k ≤ 57600/(576 + 49k)` (Bernoulli) e `E_k → 0`.
* Ordens mínimas exatas para `ε = 10⁻¹, 10⁻³, 10⁻⁶` (`85`, `142`, `226`), decididas em `ℚ`, com a
  insuficiência da ordem anterior.
* Valor e estado: `T_ε(E) = 1 ⟺ |E| ≤ ε`; a tolerância **não** substitui igualdade; a passagem
  rigorosa é `(∀ ε > 0, |E| ≤ ε) → E = 0` (`exatidao`).
* Polaridades de uma energia mínima `Λ`: `Λ = Λ⁺ − Λ⁻`, `|Λ| = Λ⁺ + Λ⁻`.
* Operador terminal abstrato `𝓡 = Σ 2^{-d} Λ⁻_d/(1+Λ⁻_d)`: `0 ≤ 𝓡 < 1`... registrado aqui só o
  lema sobre uma sequência abstrata `Λ`: `𝓡 = 0 ⟺ ∀ d, Λ_d ≥ 0`. A ponte `𝓡 = 0 ⟺ RH` depende
  da fatoração de Hadamard de Ξ (PROOF_REQUIRED); estado FDE de `𝓡`: (0,0).
-/

open Filter Topology

namespace ATK.ResidualModel

/-- `E_k = 100·(576/625)^k`. -/
noncomputable def E (k : ℕ) : ℝ := 100 * (576 / 625 : ℝ) ^ k

theorem E_pos (k : ℕ) : 0 < E k := by unfold E; positivity

/-- Cota de Bernoulli: `E_k ≤ 57600/(576 + 49k)`. -/
theorem E_le (k : ℕ) : E k ≤ 57600 / (576 + 49 * k) := by
  have hb : 1 + (k : ℝ) * (49 / 576) ≤ (1 + 49 / 576) ^ k :=
    one_add_mul_le_pow (by norm_num) k
  have hq : (1 + 49 / 576 : ℝ) = 625 / 576 := by norm_num
  rw [hq] at hb
  have hinv : (576 / 625 : ℝ) ^ k = 1 / (625 / 576) ^ k := by
    rw [div_pow, div_pow, one_div, inv_div]
  have hden : 0 < 576 + 49 * (k : ℝ) := by positivity
  have hpow : 0 < (625 / 576 : ℝ) ^ k := by positivity
  unfold E
  rw [hinv, le_div_iff₀ hden]
  rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hpow]
  nlinarith [hb]

/-- `E_k → 0`. -/
theorem E_tendsto : Tendsto E atTop (𝓝 0) := by
  unfold E
  have : Tendsto (fun k : ℕ => (576 / 625 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using this.const_mul 100

/-- Ordem mínima para `ε = 1/10`: `85`. -/
theorem ordem_um : E 85 ≤ 1 / 10 ∧ 1 / 10 < E 84 := by
  unfold E; constructor <;> norm_num

/-- Ordem mínima para `ε = 10⁻³`: `142`. -/
theorem ordem_tres : E 142 ≤ 1 / 1000 ∧ 1 / 1000 < E 141 := by
  unfold E; constructor <;> norm_num

/-- Ordem mínima para `ε = 10⁻⁶`: `226`. -/
theorem ordem_seis : E 226 ≤ 1 / 1000000 ∧ 1 / 1000000 < E 225 := by
  unfold E; constructor <;> norm_num

/-! ## Valor e estado -/

open Classical in
/-- Operador de aceitação por tolerância. -/
noncomputable def T (ε x : ℝ) : ℕ := if |x| ≤ ε then 1 else 0

/-- Para `ε > 0` fixo, o estado de `E_k` é eventualmente `1`. -/
theorem T_eventually_one {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, T ε (E k) = 1 := by
  have h := (E_tendsto.eventually (gt_mem_nhds hε))
  filter_upwards [h] with k hk
  unfold T
  rw [if_pos]
  rw [abs_of_pos (E_pos k)]
  exact hk.le

/-- **Exatidão**: só `(∀ ε > 0, |x| ≤ ε)` dá `x = 0`. -/
theorem exatidao {x : ℝ} (h : ∀ ε > 0, |x| ≤ ε) : x = 0 := by
  by_contra hx
  have hpos : 0 < |x| := abs_pos.mpr hx
  have := h (|x| / 2) (by positivity)
  linarith

/-- A tolerância sozinha não dá igualdade: `T_{1/10}(E 85) = 1` e `E 85 ≠ 0`. -/
theorem tolerancia_nao_e_igualdade : T (1 / 10) (E 85) = 1 ∧ E 85 ≠ 0 := by
  refine ⟨?_, (E_pos 85).ne'⟩
  unfold T
  rw [if_pos]
  rw [abs_of_pos (E_pos 85)]
  exact ordem_um.1

/-! ## Polaridades de uma energia mínima -/

/-- `Λ⁺ = (|Λ| + Λ)/2`. -/
noncomputable def pos (x : ℝ) : ℝ := (|x| + x) / 2

/-- `Λ⁻ = (|Λ| − Λ)/2`. -/
noncomputable def neg (x : ℝ) : ℝ := (|x| - x) / 2

theorem pos_sub_neg (x : ℝ) : pos x - neg x = x := by unfold pos neg; ring

theorem pos_add_neg (x : ℝ) : pos x + neg x = |x| := by unfold pos neg; ring

theorem neg_nonneg (x : ℝ) : 0 ≤ neg x := by
  unfold neg; linarith [le_abs_self x]

theorem neg_eq_zero_iff (x : ℝ) : neg x = 0 ↔ 0 ≤ x := by
  unfold neg
  constructor
  · intro h
    have : |x| = x := by linarith
    rw [← this]; exact abs_nonneg x
  · intro h; rw [abs_of_nonneg h]; ring

/-- Termo do operador `𝓡`. -/
noncomputable def termo (Λ : ℕ → ℝ) (d : ℕ) : ℝ := (1 / 2 : ℝ) ^ d * (neg (Λ d) / (1 + neg (Λ d)))

theorem termo_nonneg (Λ : ℕ → ℝ) (d : ℕ) : 0 ≤ termo Λ d := by
  unfold termo
  have := neg_nonneg (Λ d)
  positivity

theorem termo_le (Λ : ℕ → ℝ) (d : ℕ) : termo Λ d ≤ (1 / 2 : ℝ) ^ d := by
  unfold termo
  have h0 := neg_nonneg (Λ d)
  have h1 : neg (Λ d) / (1 + neg (Λ d)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h2 : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
  calc (1 / 2 : ℝ) ^ d * (neg (Λ d) / (1 + neg (Λ d))) ≤ (1 / 2 : ℝ) ^ d * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = (1 / 2 : ℝ) ^ d := mul_one _

theorem termo_summable (Λ : ℕ → ℝ) : Summable (termo Λ) :=
  Summable.of_nonneg_of_le (termo_nonneg Λ) (termo_le Λ)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- `𝓡(Λ)`. -/
noncomputable def R (Λ : ℕ → ℝ) : ℝ := ∑' d, termo Λ d

theorem R_nonneg (Λ : ℕ → ℝ) : 0 ≤ R Λ := tsum_nonneg (termo_nonneg Λ)

/-- **Prova e refutação no mesmo número**: `𝓡 = 0 ⟺ ∀ d, Λ_d ≥ 0`. -/
theorem R_eq_zero_iff (Λ : ℕ → ℝ) : R Λ = 0 ↔ ∀ d, 0 ≤ Λ d := by
  constructor
  · intro h d
    have hs : HasSum (termo Λ) 0 := by
      have := (termo_summable Λ).hasSum
      unfold R at h
      rwa [h] at this
    have hz := (hasSum_zero_iff_of_nonneg (termo_nonneg Λ)).mp hs
    have hd := congrFun hz d
    have hn := neg_nonneg (Λ d)
    unfold termo at hd
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
    have h3 : neg (Λ d) / (1 + neg (Λ d)) = 0 := by
      rcases mul_eq_zero.mp hd with h | h
      · exact absurd h h2.ne'
      · exact h
    have h4 : neg (Λ d) = 0 := by
      rcases div_eq_zero_iff.mp h3 with h | h
      · exact h
      · linarith
    exact (neg_eq_zero_iff _).mp h4
  · intro h
    unfold R
    have : termo Λ = fun _ => 0 := funext fun d => by
      unfold termo; rw [(neg_eq_zero_iff _).mpr (h d)]; simp
    rw [this, tsum_zero]

end ATK.ResidualModel

#print axioms ATK.ResidualModel.E_le
#print axioms ATK.ResidualModel.E_tendsto
#print axioms ATK.ResidualModel.ordem_um
#print axioms ATK.ResidualModel.ordem_tres
#print axioms ATK.ResidualModel.ordem_seis
#print axioms ATK.ResidualModel.T_eventually_one
#print axioms ATK.ResidualModel.exatidao
#print axioms ATK.ResidualModel.tolerancia_nao_e_igualdade
#print axioms ATK.ResidualModel.R_eq_zero_iff
