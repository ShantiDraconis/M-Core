import ATK.Lemas.RH.Reciproca
import Main

/-!
# RH-L1x · Cota do resíduo pela prova externa

1. **Proposição.** RH-L1, obtido da prova externa de RH.
2. **Enunciado Lean (molde).** `ATK.Lemas.RH.CotaResidual` (o mesmo molde de RH-L1).
3. **Parâmetros.** os de RH-L1.
4. **Margem.** qualitativa (vale para todo ε > 0).
5. **Alcance.** o mesmo de RH-L1.
6. **Evidência.** `riemannHypothesis` de `lsernau/grh-lean@72fead10` (módulo `Main`) aplicado à recíproca RH-R1 (`cotaResidual_of_rh`).
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** dependência Lake `GRH` (PR #203); RH-R1.
10. **Prova Lean.** `ATK.Lemas.RH.cotaResidual_externa`.
11. **Ligação com o produtor.** fecha RH-L1 e, com RH-L4, dá RH. Não é uma prova nova: a matemática vem da prova externa; a necessidade de Báez-Duarte vem do ATK.
-/

set_option autoImplicit false

namespace ATK.Lemas.RH

theorem cotaResidual_externa : CotaResidual := cotaResidual_of_rh _root_.riemannHypothesis

end ATK.Lemas.RH

#print axioms ATK.Lemas.RH.cotaResidual_externa
