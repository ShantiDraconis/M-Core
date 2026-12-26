import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elo RH.3: a condensação `cD₃ ≥ 0` em toda janela não basta

Variante fortalecida de RH.3 refutada no kernel: "se uma sequência positiva de coeficientes tem
`cD₃ ≥ 0` em toda janela (as mesmas janelas `3×3` de `ATK.ObligationChains.janela`) e é
log-côncava, então o polinômio gerador tem só raízes reais". Contraexemplo: `1, 6, 6, 3`
(polinômio `1 + 6x + 6x² + 3x³`). Todas as janelas têm determinante `≥ 0`, a sequência é
log-côncava, e mesmo assim o polinômio tem raízes não reais (discriminante `-17/3` na forma mônica).
O primeiro menor de Toeplitz negativo tem ordem 4 (`= -216`).

Consequência para a cadeia: `RH_CD3` continua necessário para `RH_TN` (`tn_cd3`), e este exemplo
mostra que, sem informação de ordem ≥ 4 ou sem a estrutura específica de `Ξ`, ele não fecha RH.
Complementa `ATK.XiTP.strict_logconcavity_not_sufficient_three` (uma janela isolada).
-/

namespace ATK.RHCD3Insuficiente

/-- A sequência `1, 6, 6, 3, 0, 0, …`. -/
def a : ℕ → ℝ
  | 0 => 1 | 1 => 6 | 2 => 6 | 3 => 3 | _ => 0

/-- Janela `n`, no mesmo formato de `ATK.ObligationChains.janela`. -/
def janela (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a (n + 2), a (n + 1), a n; a (n + 3), a (n + 2), a (n + 1); a (n + 4), a (n + 3), a (n + 2)]

theorem a_nonneg (k : ℕ) : 0 ≤ a k := by
  rcases k with _ | _ | _ | _ | k <;> norm_num [a]

theorem janela_det_nonneg (n : ℕ) : 0 ≤ (janela n).det := by
  rcases n with _ | _ | _ | _ | n
  all_goals simp [janela, Matrix.det_fin_three, a]
  all_goals norm_num

theorem logconcava (k : ℕ) : a k * a (k + 2) ≤ a (k + 1) ^ 2 := by
  rcases k with _ | _ | _ | _ | k <;> norm_num [a]

/-- O menor de Toeplitz de ordem 4 nas linhas `2,3,4,5` e colunas `0,1,2,3` é `-216`. -/
theorem menor4_negativo :
    Matrix.det (!![a 2, a 1, a 0, 0; a 3, a 2, a 1, a 0; a 4, a 3, a 2, a 1; a 5, a 4, a 3, a 2] :
      Matrix (Fin 4) (Fin 4) ℝ) = -216 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, a]
  simp [Fin.succAbove, Fin.lt_def, Matrix.cons_val]
  norm_num

/-- `1 + 6x + 6x² + 3x³` não se fatora com três raízes reais. -/
theorem sem_raizes_reais :
    ¬ ∃ r₁ r₂ r₃ : ℝ, ∀ x : ℝ, 1 + 6 * x + 6 * x ^ 2 + 3 * x ^ 3 = 3 * (x - r₁) * (x - r₂) * (x - r₃) := by
  rintro ⟨r₁, r₂, r₃, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have e3 : r₁ * r₂ * r₃ = -1 / 3 := by nlinarith
  have e1 : r₁ + r₂ + r₃ = -2 := by nlinarith
  have e2 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = 2 := by nlinarith
  have disc : ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 =
      (r₁ + r₂ + r₃) ^ 2 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 2
        - 4 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 3 - 4 * (r₁ + r₂ + r₃) ^ 3 * (r₁ * r₂ * r₃)
        + 18 * (r₁ + r₂ + r₃) * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * (r₁ * r₂ * r₃)
        - 27 * (r₁ * r₂ * r₃) ^ 2 := by ring
  rw [e1, e2, e3] at disc
  nlinarith [sq_nonneg ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃))]

/-- **Refutação da variante fortalecida de RH.3**: janelas `cD₃ ≥ 0` e log-concavidade em toda a
sequência não implicam raízes reais. -/
theorem cd3_nao_suficiente :
    ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ (∀ k, b k * b (k + 2) ≤ b (k + 1) ^ 2) ∧
      (∀ n, 0 ≤ (!![b (n + 2), b (n + 1), b n; b (n + 3), b (n + 2), b (n + 1);
        b (n + 4), b (n + 3), b (n + 2)] : Matrix (Fin 3) (Fin 3) ℝ).det) ∧
      ¬ ∃ r₁ r₂ r₃ : ℝ, ∀ x : ℝ,
        b 0 + b 1 * x + b 2 * x ^ 2 + b 3 * x ^ 3 = b 3 * (x - r₁) * (x - r₂) * (x - r₃) :=
  ⟨a, a_nonneg, logconcava, janela_det_nonneg, by simpa [a] using sem_raizes_reais⟩

end ATK.RHCD3Insuficiente

#print axioms ATK.RHCD3Insuficiente.janela_det_nonneg
#print axioms ATK.RHCD3Insuficiente.logconcava
#print axioms ATK.RHCD3Insuficiente.menor4_negativo
#print axioms ATK.RHCD3Insuficiente.sem_raizes_reais
#print axioms ATK.RHCD3Insuficiente.cd3_nao_suficiente
