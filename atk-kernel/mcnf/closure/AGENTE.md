# CLOSURE — agente de fechamento de Shanti Draconis

O fechamento nao depende da Clay nem de aceitacao externa. Depende de um termo de prova que o
kernel aceite, so com propext, Classical.choice e Quot.sound.

## O que esta implementado (`mcnf/closure.py`)
| Passo | Estado |
|---|---|
| Fixar enunciados, recuperar evidencias, grafo de dependencias | roda os agentes e o auditor; varre a ponta de todas as branches |
| Achar a primeira inferencia aberta | tabela abaixo (leitura humana sobre os JSON) |
| Procurar lemas, construir argumentos, contraexemplos, revisar quantificadores | NAO e codigo: e trabalho de raciocinio (pessoa ou modelo), a pedido |
| Formalizar e submeter ao kernel | falta maquina ou CI com Lean |
| Retornar PROVED / REFUTED / PARTIAL / UNRESOLVED | so o auditor; hoje UNRESOLVED nas sete |

## Primeira execucao (08/12/2026)
448 branches, 2574 versoes de arquivos .lean, 11 candidatos textuais, 1549 caminhos .lean fora da main.
Auditor: 0/7, FINAL_ROOT null.

## Onde intervir
| Linha | Intervencao | Estado |
|---|---|---|
| RH | compilar o PR #203 (`ATK/Terminal/RH.lean`), depois `python3 scripts/instalar_portao.py RH` | escrito, nunca compilado |
| Beal | B2: `atk-fermat/` (o arquivo estima ~530 h de CPU); depois B8; O2 | O2 aberta |
| NS | O3 | aberta |
| PNP | O4 | aberta |
| Hodge | L3, B5, O5 | abertas |
| BSD | L4, B6, O6, O7 | abertas |
| YM | L5, B7, O8 | abertas |
| auditor | fixar o modelo genuino em `universal_green.py` | falha conhecida, aguarda decisao |

## Candidatos descartados
`RH_final` e `Hodge_final` (kernelaudit/outros/horizon) usam `axiom`. `riemann_hypothesis`
(riemann-i-*) esta em projeto que declara axiomas. `rh_por_sorry` usa sorry.

## Limites
Busca textual; so a ponta de cada branch; so a M-Core (nao os outros repositorios).
