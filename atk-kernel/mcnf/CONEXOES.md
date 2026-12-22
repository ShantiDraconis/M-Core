# Conexoes propostas x obrigacoes

Gerado por `mcnf/conexoes.py`. Nao roda Lean; nao certifica nada.

## Linhas (calculado dos JSON)

| Linha | Pontes | Obrigacoes abertas | Ligacao |
|---|---|---|---|
| RH | B1 PROVADA_NO_KERNEL | O1m OPEN_MATH | — |
| Beal | B2 PARCIAL_NO_MODELO_DO_LANE, B8 PUBLICADA_NAO_FORMALIZADA | O2 OPEN_MATH | — |
| NS | B3 PROVADA_NO_KERNEL | O3 OPEN_MATH | L1 CLOSED |
| PNP | B4 PROVADA_NO_KERNEL | O4 OPEN_MATH | L2 CLOSED |
| Hodge | B5 PUBLICADA_NAO_FORMALIZADA | O5 OPEN_MATH | L3 NAO_EXISTE_NA_MATHLIB |
| BSD | B6 PUBLICADA_NAO_FORMALIZADA | O6 OPEN_MATH, O7 OPEN_MATH | L4 PARTE_DO_POSTO_NO_KERNEL |
| YM | B7 PUBLICADA_NAO_FORMALIZADA | O8 OPEN_MATH | L5 NAO_EXISTE_NA_MATHLIB |

## Propostas (leitura; teoremas conferidos no TSV)

| Proposta | Alvo | Conexao | Conclusao | Teoremas no TSV |
|---|---|---|---|---|
| Rota de aproximacao arbitraria (AdaptiveRoutes) | O1m | EQUIVALENTE | mesma dificuldade de RH | `ATK.NecessidadeRH.rh_iff_iInf_DN` |
| A42: testemunhas, D_N < 8/25 para N>=6 | O1m | JA SUPERADA | o repositorio ja tem D_2 < 0,29 (CI de 25/11 passou; ausente do TSV) e D_N e decrescente | `ATK.GramDois.D2_cotas` (fora do TSV), `ATK.RiemannConcrete.DN_antitone` |
| A39: momento da cauda S_N = soma c_k/k | O1m | NECESSARIA | residuo >= S_N^2; toda sequencia testemunha precisa de S_N -> 0 | — |
| A40: contracao x_{n+1} = L + q(x_n - L) | O1m | ROTA FECHADA | com o piso logaritmico (publicado, hipotese PisoLog) nao ha q<1 com D_2N <= q D_N | `ATK.FinalRoot.rota_contracao_morta` |
| Zeros direcionados (null^+): D_N -> 0 por cima | O1m | EQUIVALENTE | como D_N >= 0, e o proprio O1m com outro nome | `ATK.NecessidadeRH.rh_iff_DN` |
| Grandezas: D_N como termo de ordem positiva em 1/log N | O1m | SUFICIENTE (mais forte) | daria RH; a algebra nao fornece a estimativa | — |
| A38: Beal_final e B8 e B2 => Beal | O2 | JA PROVADA | e a reducao que o repositorio ja tem | `ATK.BealCompleto.beal_teorema_completo` |
| Exclusao modulo 4 (impar, impar, quadrado par) | O2 | SUBCASO | elementar; ainda nao ligada aos expoentes da rota residual | — |
| Duas cotas de enstrofia por meio intervalo | O3 | EQUIVALENTE | tome B = C | — |
| Linguagem separadora arbitraria | O4 | EQUIVALENTE | mesma dificuldade de SAT fora de P (com B4) | — |
| Familia geradora de classes algebricas | O5 | EQUIVALENTE | reescreve a inclusao H <= A | — |
| Duas desigualdades de posto | O6 | EQUIVALENTE | antissimetria | — |
| Monotonia da lacuna espectral | O8 | FERRAMENTA | enfraquece uma lacuna ja provada; nao produz nenhuma | — |
| Dependencia do modelo (Hodge, BSD, YM) | L3 L4 L5 | NECESSARIA (nao compilada) | sem o modelo genuino o enunciado parametrico nao decide nada | — |
| MCoreFalta: a falta como conjunto de obrigacoes | todas | CONTABILIDADE | mede e propaga lacunas; nao preenche | — |
| Tipos de nulo, indeterminados, marcas em true/false | nenhuma | SEM CONEXAO ACHADA | os sete enunciados usam igualdade usual; nenhuma lema liga as marcas a um produtor | — |
| Eixo Riemann, ATK-I, Terceiro Templo | nenhuma | NAO EXAMINADA | ficaram fora desta rodada | — |
