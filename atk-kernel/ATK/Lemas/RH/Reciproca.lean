import ATK.Lemas.RH.Montagem
import ATK.NecessidadeRH

/-!
# RH-R1 · Recíproca do núcleo: juízo de circularidade

1. **Proposição.** RH implica RH-L1; logo RH-L1 é equivalente a RH.
2. **Enunciado Lean (molde).** `RiemannHypothesis → CotaResidual` e `CotaResidual ↔ RiemannHypothesis`.
3. **Parâmetros.** nenhum.
4. **Margem.** qualitativa.
5. **Alcance.** o mesmo de RH-L1.
6. **Evidência.** `ATK.NecessidadeRH.rh_iff_iInf_DN` (necessidade de Báez-Duarte, no ATK) e `exists_lt_of_ciInf_lt` duas vezes; a ida é `montagem` (RH-L4).
7. **Estado.** calculado por `scripts/lemas.py` a partir do kernel (não é digitado aqui).
8. **Causa.** —
9. **Dependências.** RH-L4, NecessidadeRH.
10. **Prova Lean.** `ATK.Lemas.RH.cotaResidual_of_rh`, `ATK.Lemas.RH.cotaResidual_iff_rh`.
11. **Ligação com o produtor.** é o veredicto que o juízo usa: como `CotaResidual ↔ RiemannHypothesis` está no kernel, RH-L1 é classificado como equivalente ao alvo e RH-L4 como reformulação. A decomposição de RH não reduziu a dificuldade na rota própria.
-/

set_option autoImplicit false

namespace ATK.Lemas.RH

theorem cotaResidual_of_rh (h : RiemannHypothesis) : CotaResidual := by
  intro ε hε
  have h0 : ⨅ N, ATK.Conditional.Riemann.DN N = 0 := ATK.NecessidadeRH.rh_iff_iInf_DN.mp h
  have h1 : ⨅ N, ATK.Conditional.Riemann.DN N < ε := by rw [h0]; exact hε
  obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt h1
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt
    (show (⨅ c : Fin N → ℝ, ATK.Conditional.Riemann.residualSq N c) < ε from hN)
  exact ⟨N, c, hc⟩

/-- **Juízo de circularidade.** O núcleo de RH é o próprio problema. -/
theorem cotaResidual_iff_rh : CotaResidual ↔ RiemannHypothesis :=
  ⟨montagem, cotaResidual_of_rh⟩

end ATK.Lemas.RH

#print axioms ATK.Lemas.RH.cotaResidual_of_rh
#print axioms ATK.Lemas.RH.cotaResidual_iff_rh
