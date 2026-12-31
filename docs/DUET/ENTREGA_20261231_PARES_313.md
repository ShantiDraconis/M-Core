# Entrega 31/12 — Os 1.245 pares do M-private #313

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515, M-private #298). Não reaberto.
Hashes anteriores do dia: #520 BealProdutores931 33119979…; #521 BealQ567 11274a67….
Prompt usado: escolha do usuário em 31/12 21:55 ("Testar os 1.245 pares").
Registro mestre lido do arquivo (exact_parameter_worklist_20261225.json, branch do registro): 348 UNVERIFIED,
terminal_discharge true = 0.

## [1] O que foi testado

Fonte: `universe/mcdo/InteractionHypergraph540.json` (M-private #313). Os 106 hiperarestas de fragmento
compartilhado, filtradas às linhas ativas, dão exatamente 1.245 pares entre 63 linhas, em 6 grupos de
linhas: 50 (certificados numéricos de RH), 6 (BSD), 3 (P vs NP), 2 (Hodge), 2 (Beal Q4/Q6), 2 (RH, já
dentro do grupo de 50). Cada par foi classificado pela forma lógica das duas hipóteses, com as definições
lidas nos repositórios de origem.

Kernel (`ATK/Pares313_20261231.lean`):
- `naReta_sub` (novo): janela contida ⇒ `NaReta` herdada.
- `jc_implica_meia`: `JC` ⇒ `NaReta 3000175342471 (3000175342471 + 1/2)` — a linha #1 do registro implica
  a #1498 (par fora dos 1.245, porque a #1 não está ativa).
- `exclusao_valor`, `exclusao_rank`, `exclusao_raiz`, `negacao_igualdade`.
- Composição de janelas adjacentes: `naReta_trans`, `rhate_estende`, `D_add` (#513), já no main.

## [2] Arquivos e hashes

- `atk-kernel/ATK/Pares313_20261231.lean` — ba8d04a5077b7b94922adbcdea71d191d174850f3f856dd5faa69c256e363ba1
- `docs/DUET/pares313/classifica.py` — 620add76b0b2ba866e0ef95f139abe4291c493c8f07488ce0ad55713845897d7
- `docs/DUET/pares313/PARES_313_CLASSIFICADOS.json` (os 1.245 pares com classe) — 8f0796dda9aa8862e06163cb3ed6507df188e21245ae27cdcc209ed4f2de44ec

## [3] Axiomas

Subconjuntos de `[propext, Classical.choice, Quot.sound]`; `exclusao_*` sem axioma.

## [4] Log (pino Lean 4.35.0 / Mathlib 56a00585)

    OK ATK/Pares313_20261231 (primeira tentativa)
    leanchecker ATK.Pares313_20261231   rc 0
    ATKExtra.lean (com o import novo)    sem erro
    varredura de ciclos atk-kernel       0 []

## [5] Tabela

| classe | pares | o que é | base no kernel |
| --- | --- | --- | --- |
| IMPLICAÇÃO_PROVADA | 0 | — | — |
| EQUIVALÊNCIA | 0 | — | — |
| COMPOSIÇÃO | 46 | janelas adjacentes (42 janelas b…aq contíguas, PT + janela Arb, Arb + meia janela #1498, 3 contagens adjacentes): juntas dão a janela unida, nenhuma implica a outra | `naReta_trans`, `rhate_estende`, `D_add` (forma do kernel; transporte das definições do clay-riemann-proof não estabelecido) |
| NEGAÇÃO | 1 | #901 `ClassP ≠ ClassNP` × #2379 `ClassP = ClassNP` | `negacao_igualdade`; a fonte tem `axiom PvsNP_Conjecture : ClassP ≠ ClassNP`, então a #901 é afirmada por axioma lá |
| CONTAMINADO_FONTE | 6 | pares entre #716, #786, #790, #1508 (BSD, mvei-formal-public) | a fonte define `analyticRank := 0` e `rootNumber := 1` como placeholders, tem `axiom analyticRank_spec` e `analyticRank_parity` com sorry; as exclusões rank 0/1 e raiz ±1 valem na forma genérica (`exclusao_rank`, `exclusao_raiz`), mas o modelo de origem não é fiel |
| NÃO_TESTÁVEL | 1 | #1152 × #2217 | a hipótese #2217 contém `sorry` |
| SÓ_MATERIAL | 1.191 | compartilham declaração, sem implicação: janelas não adjacentes (1.179), Beal Q4 × Q6 (famílias disjuntas, as duas necessárias em `beal_iff_sete`), BSD realizável baixo × alto (complementares), definições distintas de P = NP | — |

Pares que mudam linha pendente: nenhum. Nenhuma baixa.

## [6] Conhecido vs. novo; propagação e corte de dependências

Novo: `naReta_sub` e a classificação completa. Propagação: como nenhum par é implicação, não há produtor
fortalecido nem consumidor a reavaliar. Cortes de dependência achados:
- `jc_implica_meia`: no consumidor `janelaContinuacao_de_contagens`, a hipótese #1498 é consequência da janela
  `JanelaContinuacao2026` (linha #1, SOURCE_CLASSIFICATION_CORRECTED_NOT_DISCHARGED). Não baixa nada enquanto
  a #1 não for certificada.
- Beal: em `ATK_all_seven_eliminate_reduced` a hipótese Q1 já está fechada (linha #1478, KERNEL_OK; `q1_fechada`
  em #520). Nada novo aqui.

Os dois resultados que a outra frente anunciou:
- Núcleo de agregação infinito-dimensional (`root/IntegralClosure.lean`, rodada 540, SHA-256 567dc187…): compilado no
  pino e leanchecker rc 0, nenhum axioma (12 `#print axioms` vazios). É um combinador lógico: `Constitution.sound`,
  `integralClosure`, `IndexedProofAggregate` com `reindex`, `compressWith`, `emptySupport_sound`. Correto, mas
  não serve folha: a conclusão G sempre vem do `finish` que o usuário fornece; nenhum enunciado das 11 folhas é
  produzido.
- Restrição de divisibilidade de Beal para potências de qualquer primo (`BealPrimePowerLift20261231.lean` e
  `BealPrimePowerOriginalConstitution20261231.lean`): NÃO_TESTÁVEL no pino; importam
  `BealDyadicSumRamification20261231`, `BealDyadicAllOrientations20261231` e `BealQ6CubicOriginalTransport20261231`,
  que não estão no main do M-Core nem na branch do registro. `BealPrimePowerAllOrientations20261231.lean` da
  rodada 540 difere do arquivo de mesmo nome já no main.

## [7] Bloqueio mínimo

Vínculo por compartilhamento não gera baixa. Os únicos pares com relação lógica são composições e uma negação; as
46 composições juntam janelas numéricas que continuam hipóteses (certificados Arb fora do kernel). Para os
resultados da outra frente: subir ao main os três módulos de Beal que faltam, para compilar no pino.

## Autoauditoria

1. Axioma fora do padrão? Não.
2. Conclusão como premissa? Não: nenhuma classe usa a hipótese de uma linha para provar a dela.
3. Lema sem prova nem import? Não.
4. Duplicata do main / banco v2/v3? Não; as composições citam #513 em vez de repetir.
5. Compila sem ciclo? Sim.

Registro mestre: 348 pendências (lido do arquivo), 0/11, 0/7, 0 baixas.
