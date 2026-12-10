import ATK.NSPequeno

/-!
# NS-L4 · Fechamento para dado pequeno

1. **Proposição.** se y′ ≤ −a·y + b·y³ para t ≥ 0, b ≥ 0, y(0) < M e b·M² < a, então y(t) ≤ M para todo t ≥ 0.
2. **Enunciado Lean (molde).** o tipo de `ATK.NSPequeno.enstrofia_limitada` (já existente).
3. **Parâmetros.** y, y′ : ℝ → ℝ diferenciável; a, b, M reais com b ≥ 0, M > 0, y 0 < M, b·M² < a.
4. **Margem.** a − b·M² > 0 (condição de dado pequeno).
5. **Alcance.** só dado pequeno; para b·y₀² > a a comparação permite explosão.
6. **Evidência.** `ATK.NSPequeno.enstrofia_limitada`.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** NS-L2.
10. **Prova Lean.** `ATK.NSPequeno.enstrofia_limitada`.
11. **Ligação com o produtor.** dá o produtor O3 só na região b·M² < a; não cobre dado grande (NS-L6).
-/

set_option autoImplicit false

#check @ATK.NSPequeno.enstrofia_limitada
#print axioms ATK.NSPequeno.enstrofia_limitada
