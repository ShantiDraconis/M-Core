# Convergência unificada — claim e escopo (21/12/2026)

## Claim (camada não clássica)

`FINAL_ROOT_MATH` fecha no estado **`CLOSED_FDE`** para as linhas que têm desenvolvimentos de
prova e de refutação no kernel (RH, Beal): `ATK.FDEClosure.closedFDE_RH_Beal`. Cada componente
recebe o valor (1,1), a teoria terminal é não trivial (`terminal_nontrivial`) e o objeto unificado
de cada linha está construído. Teorema condicional geral:
`ATK.FDEClosure.coexistencia_final_root_math : (∀ i, Coexistencia S i) → Nonempty (FINAL_ROOT_MATH S)`.

## Escopo exato

* `CLOSED_FDE` vale para um enunciado e para a sua negação (`closed_fde_nao_decide`): ele não
  decide o enunciado clássico.
* `FINAL_ROOT` clássico: **0/7**. Nenhuma linha clássica fechou.
* Elos abertos: 11 (`ATK.ObligationChains.elosAbertos`). Hodge, Yang–Mills, NS, P vs NP e BSD não
  têm ainda desenvolvimentos de prova e refutação no kernel; por isso `CLOSED_FDE` hoje cobre 2
  das 7 linhas.
* No kernel clássico, `P ∧ ¬P` como hipótese explode
  (`ATK.Experiments.CoexistenceKernel.explosao_final_root`); na camada FDE o estado (1,1) não
  explode (`fde_nao_explode`). O experimento não é importado pelo arquivo terminal.

## Auditoria (Lean 4.35.0, Mathlib 56a0058, compilação local)

```
'ATK.FDEClosure.coexistencia_final_root_math' does not depend on any axioms
'ATK.FDEClosure.closedFDE_RH_Beal' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATK.FDEClosure.closed_fde_nao_decide' depends on axioms: [propext, Quot.sound]
'ATK.Experiments.CoexistenceKernel.explosao_final_root' does not depend on any axioms
'ATK.Experiments.CoexistenceKernel.fde_nao_explode' depends on axioms: [propext]
'ATK.ObligationChains.caixa4' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATK.ObligationChains.testemunhaFinalRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`gate/check_gate.py` = PASS em ObligationChains, JointFunctionals, MissingParameters,
ResidualFrontier, FDEClosure, Coexistence, Experiments/CoexistenceKernel e FinalCertificate.
