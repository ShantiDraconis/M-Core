import ATK.LigacaoNS

/-!
# NS-Q1 · Juízo de quantificadores do molde NS-L6

1. **Proposição.** com `∃ B` depois de `∀ t`, a cota a priori é trivial (B = enstrofia em t); por isso, no molde NS-L6, B pode depender de (u₀, T), mas não de t.
2. **Enunciado Lean (molde).** `∀ u₀, Admissible u₀ → ∀ T > 0, SmoothOn u₀ T → ∀ t ∈ [0,T), ∃ B, enstrophy u₀ t ≤ B`.
3. **Parâmetros.** u₀ : ℝ × (E3 → E3), T : ℝ, t : ℝ.
4. **Margem.** nula (B = enstrofia em t).
5. **Alcance.** `ATK.LigacaoNS.modeloNS`.
6. **Evidência.** prova de uma linha abaixo.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** nenhuma.
10. **Prova Lean.** `ATK.Lemas.NS.variante_trivial`.
11. **Ligação com o produtor.** é o teste de quantificador de NS-L6: a ordem `∃ B, ∀ t` é a que carrega conteúdo.
-/

set_option autoImplicit false

namespace ATK.Lemas.NS

theorem variante_trivial :
    ∀ u₀, ATK.LigacaoNS.modeloNS.Admissible u₀ → ∀ T : ℝ, 0 < T →
      ATK.LigacaoNS.modeloNS.SmoothOn u₀ T →
      ∀ t ∈ Set.Ico (0 : ℝ) T, ∃ B : ℝ, ATK.LigacaoNS.modeloNS.enstrophy u₀ t ≤ B :=
  fun _ _ _ _ _ _ _ => ⟨_, le_rfl⟩

end ATK.Lemas.NS

#print axioms ATK.Lemas.NS.variante_trivial
