import ATK.Lemas.RH.Limite
import ATK.BaezDuarteBridge

/-!
# RH-L4 · Montagem: cota ⇒ RH

1. **Proposição.** RH-L1 implica RH.
2. **Enunciado Lean (molde).** `ATK.Lemas.RH.Montagem : Prop := CotaResidual → RiemannHypothesis`.
3. **Parâmetros.** nenhum.
4. **Margem.** qualitativa.
5. **Alcance.** enunciado oficial (Mathlib).
6. **Evidência.** composição de RH-L2 e RH-L3, abaixo.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** RH-L2, RH-L3.
10. **Prova Lean.** `ATK.Lemas.RH.montagem`.
11. **Ligação com o produtor.** isola RH-L1, mas é **reformulação**: com RH-R1, `CotaResidual ↔ RiemannHypothesis` está no kernel (`cotaResidual_iff_rh`). Não reduz a dificuldade na rota própria.
-/

set_option autoImplicit false

namespace ATK.Lemas.RH

/-- **Molde RH-L4.** -/
def Montagem : Prop := CotaResidual → RiemannHypothesis

theorem montagem : Montagem := fun h =>
  ATK.BaezDuarteBridge.baezDuarteCriterion (limite_de_cota h)

end ATK.Lemas.RH

#print axioms ATK.Lemas.RH.montagem
