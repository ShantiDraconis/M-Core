import ATK.RiemannConcrete
import ATK.RiemannFaithful

/-!
# RH-Q1 · Juízo de quantificadores do molde RH-L1

1. **Proposição.** a ordem `∀ N, ∃ c, residualSq N c < ε` (sem `∀ ε` na frente, ε fixo) é falsa para ε ≤ 1; por isso o molde de RH-L1 é `∀ ε > 0, ∃ N, ∃ c`.
2. **Enunciado Lean (molde).** `¬ ∀ N : ℕ, ∃ c : Fin N → ℝ, residualSq N c < 1 / 2`.
3. **Parâmetros.** ε = 1/2 (qualquer ε ≤ 1 serve); contraexemplo em N = 0.
4. **Margem.** D_0 − ε = 1 − 1/2 = 1/2, exata (`DN_zero_eq_one`).
5. **Alcance.** a distância literal de Báez-Duarte.
6. **Evidência.** `RiemannConcrete.DN_le_residualSq`, `RiemannFaithful.DN_zero_eq_one`.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** nenhuma.
10. **Prova Lean.** `ATK.Lemas.RH.ordem_trocada_falsa`.
11. **Ligação com o produtor.** é o teste de quantificador do molde RH-L1: a variante com `∀ N` antes de `∃ c` e ε fixo cai num contraexemplo pequeno; o `∃ N` tem de depender de ε.
-/

set_option autoImplicit false

namespace ATK.Lemas.RH

theorem ordem_trocada_falsa :
    ¬ ∀ N : ℕ, ∃ c : Fin N → ℝ, ATK.Conditional.Riemann.residualSq N c < 1 / 2 := by
  intro h
  obtain ⟨c, hc⟩ := h 0
  have h1 := ATK.RiemannConcrete.DN_le_residualSq 0 c
  rw [ATK.RiemannFaithful.DN_zero_eq_one] at h1
  linarith

end ATK.Lemas.RH

#print axioms ATK.Lemas.RH.ordem_trocada_falsa
