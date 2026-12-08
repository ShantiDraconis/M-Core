import ATK.BaezDuarteBridge

/-!
# RH-L3 · Transferência de Báez-Duarte

1. **Proposição.** se D_N → 0, então RH (direção de suficiência do critério de Nyman–Beurling–Báez-Duarte).
2. **Enunciado Lean (molde).** `ATK.Conditional.Riemann.BaezDuarteCriterion : Prop` (já existente).
3. **Parâmetros.** nenhum.
4. **Margem.** qualitativa (implicação).
5. **Alcance.** todo zero não trivial de ζ (enunciado `RiemannHypothesis` da Mathlib).
6. **Evidência.** `ATK.BaezDuarteBridge.baezDuarteCriterion` (ponte B1, registrada como PROVADA_NO_KERNEL em `obligations.json`).
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** nenhuma além da Mathlib.
10. **Prova Lean.** `ATK.BaezDuarteBridge.baezDuarteCriterion` (não reformalizado aqui).
11. **Ligação com o produtor.** leva o produtor O1m ao enunciado oficial; é `rh_iff_DN.mpr` no portão.
-/

set_option autoImplicit false

#check (ATK.BaezDuarteBridge.baezDuarteCriterion : ATK.Conditional.Riemann.BaezDuarteCriterion)
#print axioms ATK.BaezDuarteBridge.baezDuarteCriterion
