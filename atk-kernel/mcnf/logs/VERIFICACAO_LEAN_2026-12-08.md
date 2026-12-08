# Verificação com Lean real — 2026-12-08

Lean 4.34.1; Mathlib compilado só em fecho parcial (2251 módulos de 8908), sem cache oficial (bloqueado, 403).
`lake build` dos módulos de suporte: exit 0. Cada rascunho foi compilado isolado com `lake env lean` (exit code registrado),
e `#print axioms` foi rodado para CADA teorema/lema do arquivo (auditoria transitiva).

| Arquivo | exit | teoremas | só axiomas padrão | sorryAx | observação |
|---|---|---|---|---|---|
| MCoreFalta | 0 | 18 | sim | não | `union_self'` auditado (regex do script não casa apóstrofo) |
| MCoreClosure | 0 | 10 | sim | não | `RiemannHypothesis` substituído por `Prop := True` (STUB): a composição `rh_fechamento` foi checada só estruturalmente |
| MCoreProducersExpr | 0 | 7 | sim | não | corrigido `noncomputable def z0pi`; usa `Real.pi_gt_three` (import de Pi.Bounds) |
| MCoreRHBridge | 0 | 7 | sim | não | `RiemannHypothesis` em STUB; ponte `HTransfer`/`HWitness`/`Báez-Duarte` só estrutural |

O que isto NÃO mostra: compilar não prova RH, nem qualquer produtor. Os arquivos foram compilados com imports mínimos do Mathlib e,
nos dois que citam `RiemannHypothesis`, com stub. Com `import Mathlib` completo e a RH real o resultado precisa ser reconfirmado.
Não foram compilados: EstadoClasse, EstadoMultiforma, Admissao, ProvadoClasse, DecomposicaoRH, MCNF.lean e o kernel ATK (exigem Mathlib completo).
O estado das sete linhas não mudou.
