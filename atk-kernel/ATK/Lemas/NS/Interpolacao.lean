import ATK.NSEnergia

/-!
# NS-L3 · Interpolação do termo não linear

1. **Proposição.** ∫ |ξ|²·|f(ξ)|·|Bq f(ξ)| ≤ 2π·L1(f)·(μ·Q 2 f + Q 1 f/μ) para todo μ > 0.
2. **Enunciado Lean (molde).** o tipo de `ATK.NSEnergia.termo_enstrofia_le` (já existente).
3. **Parâmetros.** f : E3 → C3 contínua com pesos polinomiais (∀ m, ∃ C, Cota m C f); μ > 0.
4. **Margem.** exata (constante 2π).
5. **Alcance.** campos de Fourier com decaimento; L1(f) = ∫|f| não é controlado pela energia em 3D.
6. **Evidência.** `ATK.NSEnergia.termo_enstrofia_le`.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** NSPicard (Bq, Cota).
10. **Prova Lean.** `ATK.NSEnergia.termo_enstrofia_le`.
11. **Ligação com o produtor.** fecha NS-L2; o fator L1(f) é o que torna a não linearidade supercrítica.
-/

set_option autoImplicit false

#check @ATK.NSEnergia.termo_enstrofia_le
#print axioms ATK.NSEnergia.termo_enstrofia_le
