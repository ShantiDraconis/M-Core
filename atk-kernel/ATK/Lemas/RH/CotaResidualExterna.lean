import ATK.Lemas.RH.CotaResidual
import ATK.NecessidadeRH
import Main

/-!
# RH-L1x · Cota do resíduo pela prova externa

1. **Proposição.** RH-L1, obtido da prova externa de RH.
2. **Enunciado Lean (molde).** `ATK.Lemas.RH.CotaResidual` (o mesmo molde de RH-L1).
3. **Parâmetros.** os de RH-L1.
4. **Margem.** qualitativa (vale para todo ε > 0).
5. **Alcance.** o mesmo de RH-L1.
6. **Evidência.** `riemannHypothesis` de `lsernau/grh-lean@72fead10` (módulo `Main`), `NecessidadeRH.rh_iff_iInf_DN`, `exists_lt_of_ciInf_lt` duas vezes.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** dependência Lake `GRH` (PR #203); RH-L1 (molde).
10. **Prova Lean.** `ATK.Lemas.RH.cotaResidual_externa`.
11. **Ligação com o produtor.** fecha RH-L1 e, com RH-L4, dá RH. Não é uma prova nova: a matemática vem da prova externa; a necessidade de Báez-Duarte vem do ATK.
-/

set_option autoImplicit false

namespace ATK.Lemas.RH

theorem cotaResidual_externa : CotaResidual := by
  intro ε hε
  have h0 : ⨅ N, ATK.Conditional.Riemann.DN N = 0 :=
    ATK.NecessidadeRH.rh_iff_iInf_DN.mp _root_.riemannHypothesis
  have h1 : ⨅ N, ATK.Conditional.Riemann.DN N < ε := by rw [h0]; exact hε
  obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt h1
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt
    (show (⨅ c : Fin N → ℝ, ATK.Conditional.Riemann.residualSq N c) < ε from hN)
  exact ⟨N, c, hc⟩

end ATK.Lemas.RH

#print axioms ATK.Lemas.RH.cotaResidual_externa
