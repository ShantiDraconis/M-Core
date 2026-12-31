# Entrega 31/12 — Beal: os 5 produtores condicionais do #931

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515, M-private #298). Não reaberto.
Hashes anteriores do dia: #516 BurnolTransferencia 5f91737c…; #517 BurnolReciproca 33a6af27….
Prompt usado: escolha do usuário em 31/12 20:32 ("Produtoe beal"). Fonte dos produtores: M-private #295,
universe/out/duet_r2_20261231/P931_PROVENIENCIA.json (atk-beal-public, commit 4a47744a).

## [1] Enunciados exatos

ABC (P931-030 `Beal_of_ABC_and_finite_check`, P931-031 `BealABCConditionalProof.toBeal`):
- `beal_iff_tail_and_check N : BealConjecture ↔ TailAbove N ∧ CheckBelow N` (todo N).
- `abc_decorativo N : (∃ A : Prop, A ∧ (A → TailAbove N) ∧ CheckBelow N) ↔ BealConjecture`.
- `check_below_infinito (hN : 2 ≤ N) : (SolAte N).Infinite` — infinitas soluções com `c ≤ N`
  (`2ⁿ⁺³ + 2ⁿ⁺³ = 2ⁿ⁺⁴`).

T59 (P931-105 `T59_modular_materializer_closes_beal`, P931-108 `T59_beyondThree_and_residual_close_beal`):
- `t59_beyondThree_iff_flt : T59FLTBeyondThree ↔ FermatLastTheorem`, com
  `T59FLTBeyondThree := ∀ p, p.Prime → 3 < p → FermatLastTheoremFor p`.
- `t59_beyondThree_ate19 : ∀ p, p.Prime → 3 < p → p ≤ 19 → FermatLastTheoremFor p`.
- `beal_imp_t59_residual : BealConjecture → ∀ d : T59ResidualCandidate, False`.

Q1–Q7 (P931-003 `ATK_all_answers_close_beal`):
- `beal_iff_sete : BealConjecture ↔ Q F1 ∧ … ∧ Q F7`, onde `Q F` = nenhuma solução dois a dois coprima
  com expoentes reduzidos (`4` ou primo ímpar) na família F; `cobertura` = toda tripla está em F1 ∨ … ∨ F7.
- `q1_fechada : Q F1` (4,4,4). `q2_de_flt : FermatLastTheorem → Q F2`. `q2_ate19`: Q2 para `p ≤ 19`.
- `q3_443_de_dm : DarmonMerelCube → Sem 4 4 3`. `q4_pp4_de_dm : DarmonMerelSq → 5 ≤ p → Sem p p 4`.
- Auxiliares: `beal_iff_noCoprime`, `beal_iff_reduzido`, `sem_de_flt`, `beal_of_abc_parts`.

## [2] Arquivo e hash

`atk-kernel/ATK/BealProdutores931_20261231.lean`
SHA-256 3311997922f49e6573de6d07a96d657b800ec1a7cbf727921ae744023bfdbd54 (30 defs/teoremas).

## [3] Axiomas

Todos os 15 `#print axioms` dão subconjuntos de `[propext, Classical.choice, Quot.sound]`.

## [4] Log (pino Lean 4.35.0 / Mathlib 56a00585)

    tentativa 1: FALHA (projeções de Prod sem simp antes de omega; omega estourou em `cobertura`)
    tentativa 2: OK ATK/BealProdutores931_20261231 (simp em SolAte; cobertura por casos + simp_all)
    leanchecker ATK.BealProdutores931_20261231   rc 0
    ATKExtra.lean (com o import novo)             sem erro
    varredura de ciclos atk-kernel                0 []
    sem sorry / native_decide / implemented_by / unsafe

## [5] Tabela

| produtor | hipótese aberta no kernel | resultado | estado | bloqueio mínimo |
| --- | --- | --- | --- | --- |
| P931-030/031 ABC | `TailAbove N` (o `ABCStatement` é decorativo) | `abc_decorativo`, `beal_iff_tail_and_check` | CIRCULAR: o pacote ⇔ Beal | teorema "ABC ⇒ cota efetiva em max(a,b,c,x,y,z)"; ABC efetivo está aberto |
| P931-030/031 ABC | `CheckBelow N` "finita" | `check_below_infinito` | REFUTADO como busca finita (para N ≥ 2) | a verificação precisa limitar a, b, x, y, z, não só c |
| P931-105/108 T59 | `T59FLTBeyondThree` | `t59_beyondThree_iff_flt`, `t59_beyondThree_ate19` | = FLT (B2, VERIFIED_EXTERNAL); kernel até p = 19 | FLT(p) para primos p ≥ 23 |
| P931-105/108 T59 | resíduo T59 | `beal_imp_t59_residual` | no kernel só Beal ⇒ resíduo; a volta (FLT ∧ resíduo ⇒ Beal) está no repo externo, não portada | eliminar todo `T59ResidualCandidate` (aberto) |
| P931-003 Q1 | — | `q1_fechada` | DEMONSTRADO | — |
| P931-003 Q2 | FLT(p), p primo ímpar | `q2_de_flt`, `q2_ate19` | kernel até p = 19; resto B2 | FLT(p) para p ≥ 23 |
| P931-003 Q3 | (4,4,p), (4,p,4), (p,4,4) | `q3_443_de_dm` | (4,4,3) sob B8; resto aberto | (4,4,p≥5) e as orientações com 4 no fim |
| P931-003 Q4 | (p,p,4), (4,p,p), (p,4,p) | `q4_pp4_de_dm` | (p,p,4), p ≥ 5, sob B8; resto aberto | (3,3,4) e as outras orientações |
| P931-003 Q5–Q7 | famílias mistas | — | ABERTO, nenhum caso fechado aqui | Q7 (três primos distintos) é o núcleo genérico |
| P931-003 agregado | Q1 ∧ … ∧ Q7 | `beal_iff_sete` | EQUIVALÊNCIA com Beal, não baixa | Q3–Q7 + B2 |

## [6] Conhecido vs. novo

Conhecido (só referenciado): `noCoprimeSolutions_iff_reduced`, `compress_solution`, `allowed`
(BealResidualPrimeRepair); `beal_iff_primitive`, `coprime_ac_de_ab`, `coprime_bc_de_ab` (BealReduction);
`T59ResidualCandidate` (BealT59ConductorRepair); `flt_iff_primos_ge_cinco` (BridgeReduction);
`flt_cinco … flt_dezenove` (FermatRegular); `sem_solucao_dm_sq/cube` (BealDarmonMerel).
`exact_Beal_iff_noCoprimeSolutions` (BealSpecificationRepair) é a mesma redução para `BealConjectureQ`;
`beal_iff_noCoprime` aqui é para a `BealConjecture` clássica.

Novo: a classificação dos 5 produtores no kernel; `abc_decorativo` e `check_below_infinito`; a
equivalência das 7 famílias com Beal (no repo externo só havia a direção Q ⇒ Beal); Q2 até 19 e as duas
subfamílias sob B8 escritas por família.

## [7] Bloqueio mínimo (INDETERMINADO para Beal)

Nenhum dos 5 é produtor incondicional. ABC: o pacote equivale a Beal e a "verificação finita" não é finita.
T59: B2 (p ≥ 23) + resíduo T59 aberto. Q1–Q7: Q1 fechada, Q2 = B2 a partir de 23, Q3/Q4 com
subfamílias sob B8, Q5–Q7 abertas. Beal segue aberta.

## Autoauditoria

1. Axioma fora do padrão? Não.
2. Conclusão como premissa? Não: as equivalências estão marcadas como equivalências; `q2_de_flt`,
   `q3_443_de_dm` e `q4_pp4_de_dm` têm B2/B8 como hipóteses explícitas, não como axiomas.
3. Lema sem prova nem import? Não.
4. Duplicata do main / banco v2/v3? Parcial: `beal_iff_noCoprime` repete para a forma clássica a redução de
   `exact_Beal_iff_noCoprimeSolutions` (forma Q); o resto é novo.
5. Compila sem ciclo? Sim.

Registro mestre: 398 intactas, 0/11, 0/7, 0 baixas.
