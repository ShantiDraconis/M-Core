import ATK.Lemas.RH.CotaResidual
import ATK.RiemannConcrete
import ATK.RiemannStates
import ATK.ContracaoDN

/-!
# RH-L2 · Lema de limite

1. **Proposição.** se vale RH-L1, então D_N → 0.
2. **Enunciado Lean (molde).** `ATK.Lemas.RH.LimiteDeCota : Prop := CotaResidual → Tendsto DN atTop (𝓝 0)`.
3. **Parâmetros.** nenhum além dos de RH-L1.
4. **Margem.** exata: inf_N D_N ≤ D_N ≤ residualSq N c < ε para todo ε > 0, e inf_N D_N ≥ 0.
5. **Alcance.** a mesma distância literal de RH-L1.
6. **Evidência.** prova abaixo, com `RiemannConcrete.DN_le_residualSq`, `RiemannConcrete.DN_tendsto_iInf` (D_N é antítona e converge ao ínfimo), `RiemannStates.iInf_DN_nonneg`, `ContracaoDN.bdd_DN`.
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** RH-L1 (como hipótese).
10. **Prova Lean.** `ATK.Lemas.RH.limite_de_cota`.
11. **Ligação com o produtor.** transforma a cota RH-L1 no produtor O1m `Tendsto DN atTop (𝓝 0)` do portão `ATK/Terminal/RH.lean`.
-/

set_option autoImplicit false

namespace ATK.Lemas.RH

/-- **Molde RH-L2.** A cota do resíduo dá `D_N → 0`. -/
def LimiteDeCota : Prop :=
  CotaResidual → Filter.Tendsto ATK.Conditional.Riemann.DN Filter.atTop (nhds 0)

theorem limite_de_cota : LimiteDeCota := by
  intro h
  have hinf : ⨅ N, ATK.Conditional.Riemann.DN N = 0 := by
    refine le_antisymm ?_ ATK.RiemannStates.iInf_DN_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, c, hc⟩ := h ε hε
    calc ⨅ N, ATK.Conditional.Riemann.DN N ≤ ATK.Conditional.Riemann.DN N :=
          ciInf_le ATK.ContracaoDN.bdd_DN N
      _ ≤ ATK.Conditional.Riemann.residualSq N c := ATK.RiemannConcrete.DN_le_residualSq N c
      _ ≤ 0 + ε := by linarith
  have ht := ATK.RiemannConcrete.DN_tendsto_iInf
  rwa [hinf] at ht

end ATK.Lemas.RH

#print axioms ATK.Lemas.RH.limite_de_cota
