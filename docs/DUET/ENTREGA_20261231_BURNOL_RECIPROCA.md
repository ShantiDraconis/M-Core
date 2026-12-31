# Entrega 31/12 — Burnol / T02: recíproca escalar

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515, M-private #298). Não reaberto.
Hashes anteriores do dia: #516 BurnolTransferencia 5f91737c…, BSDO7Esqueleto 129fd72f….
Prompt usado: escolha do usuário em 31/12 20:32 ("Recíproca de Burnol").

## [1] Enunciado exato

- `rh_imp_scalar_div (h : RiemannHypothesis) : Σ_{j<J} aEsc j → ∞`, com
  `aEsc j = u_{j+1}² / (s_{j+1} · D_{j+1})` (perda relativa; `1 − aEsc j = D_{j+2}/D_{j+1}`).
- `rh_iff_scalar_lower : RiemannHypothesis ↔ ∃ a, (∀ j, a j · s_{j+1} · D_{j+1} ≤ u_{j+1}²) ∧ Σ a_j → ∞`.
- `T02_scalar_exact j`: com `y = u_{j+1}/s_{j+1}`, `(s·y)² = s·(y·(s·y)) = u²` e
  `blockEnergy (·+1) j = y·(s·y)`: no bloco escalar T02 é igualdade e a energia é `⟪y, S y⟫`.
- Auxiliares: `aEsc_nonneg`, `aEsc_low` (cota com igualdade), `DN_step`, `DN_antitone`,
  `exp_neg_two_le` (`exp(−2t) ≤ 1 − t` em `[0, 1/2]`).

Prova da recíproca: se `Σ aEsc` fosse limitada por B, `aEsc → 0`; a partir de `j0` vale `aEsc ≤ 1/2`,
logo `D_{j+2} ≥ e^{−2·aEsc j}·D_{j+1}` e `D_N ≥ D_{j0+1}·e^{−2B} > 0` para todo N (antítona antes de
`j0+1`). Isso é um piso uniforme, que `DN_uniform_floor_iff_not_RH` diz ser ¬RH.

## [2] Arquivo e hash

`atk-kernel/ATK/SGD/BurnolReciproca20261231.lean`
SHA-256 33a6af271f5034cf7c8efaa53b44e8a3385054a1479e44ac6091d91002bc3619.
Também: uma linha de veto em `docs/DUET/bsd_o7_sha_leitura_natcard.md` ("#Ш = 0 como Ш tem 0 elementos").

## [3] Axiomas

    'ATK.SGD.BurnolReciproca.rh_imp_scalar_div' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ATK.SGD.BurnolReciproca.rh_iff_scalar_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ATK.SGD.BurnolReciproca.T02_scalar_exact' depends on axioms: [propext, Classical.choice, Quot.sound]

## [4] Log (pino Lean 4.35.0 / Mathlib 56a00585)

    tentativa 1: FALHA (ring sem meta após field_simp; le_or_lt renomeado para le_or_gt)
    tentativa 2: OK ATK/SGD/BurnolReciproca20261231
    leanchecker ATK.SGD.BurnolReciproca20261231   rc 0
    ATKExtra.lean (com o import novo)              sem erro
    varredura de ciclos atk-kernel                 0 []
    sem sorry / native_decide / implemented_by / unsafe

## [5] Tabela

| teorema | axiomas | hash | estado | C(y) ou bloqueio |
| --- | --- | --- | --- | --- |
| rh_imp_scalar_div | padrão | 33a6af27… | DEMONSTRADO (RH ⇒ …) | — |
| rh_iff_scalar_lower | padrão | 33a6af27… | EQUIVALÊNCIA DEMONSTRADA, não prova de RH | lado direito aberto |
| T02_scalar_exact | padrão | 33a6af27… | DEMONSTRADO (caso 1×1) | blocos de dimensão > 1 fora |
| rh_of_T02_block_lower (#516) | padrão | 5f91737c… | TRANSFERÊNCIA | idem |

## [6] Conhecido vs. novo

Conhecido: `rh_of_scalar_lower`, `blockEnergy_single` (#516), `perda_relativa`, `DN_succ`,
`DN_uniform_floor_iff_not_RH`, `rh_iff_log_diverge` (GramSchur). Novo: a recíproca escalar no kernel
(antes estava só no texto da #516), a equivalência `rh_iff_scalar_lower` e T02 exato no bloco 1×1.

## [7] Bloqueio mínimo

O lado direito de `rh_iff_scalar_lower` é equivalente a RH, agora com prova no kernel nas duas direções.
A rota "cota inferior escalar" não pode produzir RH sem provar algo do mesmo tamanho que RH. Saída que
sobra: blocos de dimensão > 1 (`K j` não consecutivo), onde a ligação de `blockEnergy` com `⟪y, S y⟫` do
complemento de Schur do bloco de Gram segue sem formalização, e onde uma cota inferior por bloco não é
automaticamente equivalente a RH. Nenhuma cota inferior de ‖r‖² independente de RH foi encontrada.

## Escopo e refutação

- Escopo: a equivalência vale só no caso escalar (`K j = j+1`, blocos 1×1). Nos blocos de dimensão > 1
  a volta RH ⇒ P não foi provada e não se declara equivalência; lá o bloqueio mínimo continua com 2 itens:
  (a) a transferência/recíproca que falta, incluindo ligar `blockEnergy` a `⟪y, S y⟫` do bloco de Gram;
  (b) a cota inferior por bloco sem RH.
- No caso escalar o bloqueio mínimo é 1 item: provar P escalar sem usar RH, direta ou indiretamente.
- Refutação: ¬RH ⇒ ¬P já valia pela contrapositiva de P ⇒ RH (#516). A recíproca acrescenta ¬P ⇒ ¬RH
  (caso escalar).

## Autoauditoria

1. Axioma fora do padrão? Não.
2. Conclusão como premissa? Não: `rh_imp_scalar_div` assume RH e prova a divergência; `rh_iff_scalar_lower`
   é equivalência, marcada como tal. Pergunta de auditoria para Burnol daqui em diante: a prova de P usa
   RH, direta ou indiretamente (lema, hipótese escondida, cota que já é RH como `D_N → 0`)? Se sim,
   INDETERMINADO mesmo que compile.
3. Lema sem prova nem import? Não.
4. Duplicata do main / banco v2/v3? Não: a recíproca não existia no kernel.
5. Compila sem ciclo? Sim.

Registro mestre: 398 intactas, 0/11, 0/7, 0 baixas. Equivalência não é baixa.
