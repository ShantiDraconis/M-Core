import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Truncamento e cauda: `X = P(X) + T(X)`

Camada pedida pelo titular (22/12/2026): uma comparação feita depois de truncar pode esconder
uma desigualdade estrita na cauda descartada.

* `cauda_decide`: em qualquer grupo aditivo linearmente ordenado, se `X = P(X) + T(X)`,
  `P(A) = P(B)` e `T(A) < T(B)`, então `A < B`.
* `projecao_nao_injetiva`: a igualdade das projeções não implica igualdade dos valores.
* Modelo concreto com os hiper-reais da Mathlib (`Hyperreal`, `ε`, `stdPart`):
  `1 < 1 + ε` e `stdPart (1 + ε) = 1` (`um_lt_um_mais_eps`, `stdPart_um_mais_eps`), e
  simetricamente `1 - ε < 1` com a mesma parte padrão.
* Nos reais, a mesma cauda some no limite: `tendsto_um_mais_dez_pow` (`1 + 10⁻ᴺ → 1`), e a
  desigualdade estrita de cada estágio não passa ao limite (`estrita_nao_passa_ao_limite`).
* Em `ℕ` não há cauda: `nat_sem_cauda`. Por isso o contraexemplo de `decodeCircuitCore_size_lt`
  (combustível `Nat` igual a `1`) não é afetado por esta camada.
-/

open Filter Topology

namespace ATK.TruncamentoCauda

section Grupo

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Decomposição exata em parte preservada e cauda. -/
structure Decomposicao (G : Type*) [AddCommGroup G] where
  P : G → G
  T : G → G
  exata : ∀ x, x = P x + T x

/-- **A cauda decide**: projeções iguais e cauda estritamente menor dão desigualdade estrita. -/
theorem cauda_decide (D : Decomposicao G) {A B : G} (hP : D.P A = D.P B) (hT : D.T A < D.T B) :
    A < B := by
  rw [D.exata A, D.exata B, hP]
  exact add_lt_add_right hT _

/-- A igualdade das projeções não implica igualdade dos valores, desde que as caudas difiram. -/
theorem projecao_nao_injetiva (D : Decomposicao G) {A B : G} (hP : D.P A = D.P B)
    (hT : D.T A ≠ D.T B) : A ≠ B := by
  intro h
  apply hT
  have e : D.P A + D.T A = D.P B + D.T B := by rw [← D.exata A, ← D.exata B, h]
  rw [hP] at e
  exact add_left_cancel e

end Grupo

/-! ## Modelo hiper-real (Mathlib) -/

open Hyperreal ArchimedeanClass

theorem um_lt_um_mais_eps : (1 : ℝ*) < 1 + ε := by
  have := epsilon_pos
  linarith

theorem um_menos_eps_lt_um : (1 : ℝ*) - ε < 1 := by
  have := epsilon_pos
  linarith

theorem stdPart_um_mais_eps : stdPart ((1 : ℝ*) + ε) = 1 := by
  rw [stdPart_add_eq_left archimedeanClassMk_epsilon_pos, stdPart_one]

theorem stdPart_um_menos_eps : stdPart ((1 : ℝ*) - ε) = 1 := by
  rw [stdPart_sub_eq_left archimedeanClassMk_epsilon_pos, stdPart_one]

/-- Três objetos distintos com a mesma parte padrão `1`. -/
theorem tres_com_parte_padrao_um :
    (1 : ℝ*) - ε < 1 ∧ (1 : ℝ*) < 1 + ε ∧
      stdPart ((1 : ℝ*) - ε) = 1 ∧ stdPart (1 : ℝ*) = 1 ∧ stdPart ((1 : ℝ*) + ε) = 1 :=
  ⟨um_menos_eps_lt_um, um_lt_um_mais_eps, stdPart_um_menos_eps, stdPart_one,
    stdPart_um_mais_eps⟩

/-- `ε` é menor que todo real positivo: o infinitesimal é a cauda que a parte padrão descarta. -/
theorem eps_menor_que_todo_real {r : ℝ} (hr : 0 < r) : ε < (r : ℝ*) := epsilon_lt_of_pos hr

/-! ## Nos reais: a cauda some no limite -/

theorem tendsto_um_mais_dez_pow :
    Tendsto (fun N : ℕ => (1 : ℝ) + (10 : ℝ)⁻¹ ^ N) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => (10 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h.const_add 1

/-- Cada estágio é estritamente maior que `1`, mas o limite é `1`: a desigualdade estrita não passa
ao limite. -/
theorem estrita_nao_passa_ao_limite :
    (∀ N : ℕ, (1 : ℝ) < 1 + (10 : ℝ)⁻¹ ^ N) ∧
      Tendsto (fun N : ℕ => (1 : ℝ) + (10 : ℝ)⁻¹ ^ N) atTop (𝓝 1) :=
  ⟨fun N => by have : (0 : ℝ) < (10 : ℝ)⁻¹ ^ N := by positivity
               linarith, tendsto_um_mais_dez_pow⟩

/-! ## Em `ℕ` não há cauda -/

/-- Em `ℕ`, `n < n` é falso: não existe cauda escondida num combustível natural. -/
theorem nat_sem_cauda (n : ℕ) : ¬ n < n := lt_irrefl n

end ATK.TruncamentoCauda

#print axioms ATK.TruncamentoCauda.cauda_decide
#print axioms ATK.TruncamentoCauda.projecao_nao_injetiva
#print axioms ATK.TruncamentoCauda.tres_com_parte_padrao_um
#print axioms ATK.TruncamentoCauda.eps_menor_que_todo_real
#print axioms ATK.TruncamentoCauda.estrita_nao_passa_ao_limite
#print axioms ATK.TruncamentoCauda.nat_sem_cauda
