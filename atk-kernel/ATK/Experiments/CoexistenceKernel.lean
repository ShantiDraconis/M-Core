import ATK.FDEClosure

/-!
# Experimento isolado: `P ∧ ¬P` no kernel clássico × estado (1,1) na camada FDE

Módulo de experimento. **Não** é importado pelo arquivo terminal, por `FINAL_ROOT` nem pelo gate.
Nenhum `axiom`: a coexistência clássica entra como variável de seção `h : P ∧ ¬P`.

(a) Clássico: com `h`, o kernel deriva `False` e qualquer `Q`, inclusive `FINAL_ROOT S` habitado e
    `FINAL_ROOT S` vazio, para qualquer especificação `S` (explosão).
(b) FDE: o estado (1,1) de um átomo é satisfazível e não acarreta um átomo arbitrário
    (não explosão); o objeto unificado `UnifiedTheorem` é habitado sob hipóteses contextualizadas
    (`ATK.Coexistence.unificadoRH`).
-/

open ATK.ConvergenceLedger ATK.Coexistence

namespace ATK.Experiments.CoexistenceKernel

section Classico

variable (P : Prop) (h : P ∧ ¬ P)
include h

/-- (a) Explosão: `P ∧ ¬P ⊢ Q` para qualquer `Q`. -/
theorem explosao (Q : Prop) : Q := absurd h.1 h.2

/-- (a) Com `P ∧ ¬P`, qualquer `FINAL_ROOT` é habitado **e** vazio. -/
theorem explosao_final_root (S : SidedSpec) :
    Nonempty (FINAL_ROOT S) ∧ IsEmpty (FINAL_ROOT S) :=
  ⟨explosao P h _, explosao P h _⟩

/-- (a) Com `P ∧ ¬P`, RH e ¬RH. -/
theorem explosao_rh : RiemannHypothesis ∧ ¬ RiemannHypothesis :=
  ⟨explosao P h _, explosao P h _⟩

end Classico

section FDE

/-- (b) O estado (1,1) do átomo 0 é satisfazível. -/
theorem fde_ambos_satisfazivel :
    ∃ v : ℕ → V4, (eval v (.atom 0)).t = true ∧ (eval v (.neg (.atom 0))).t = true :=
  ⟨vBoth, rfl, rfl⟩

/-- (b) Não explosão: `p, ¬p ⊭ q`. -/
theorem fde_nao_explode : ¬ Entails [.atom 0, .neg (.atom 0)] (.atom 1) := no_explosion

/-- (b) Objeto unificado habitado sob hipóteses contextualizadas (RH). -/
noncomputable def fde_unificado_rh : Unified RiemannHypothesis := unificadoRH

end FDE

end ATK.Experiments.CoexistenceKernel

#print axioms ATK.Experiments.CoexistenceKernel.explosao
#print axioms ATK.Experiments.CoexistenceKernel.explosao_final_root
#print axioms ATK.Experiments.CoexistenceKernel.explosao_rh
#print axioms ATK.Experiments.CoexistenceKernel.fde_ambos_satisfazivel
#print axioms ATK.Experiments.CoexistenceKernel.fde_nao_explode
#print axioms ATK.Experiments.CoexistenceKernel.fde_unificado_rh
