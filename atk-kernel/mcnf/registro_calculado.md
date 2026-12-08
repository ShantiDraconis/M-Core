# Registro calculado das 7 linhas

Gerado por `mcnf/gerar_registro.py`; nada digitado. Lê o TSV gravado, não roda Lean.

| Linha | faithful | ligação (status) | portão no TSV | arquivo | só axiomas padrão | grau mín. | falta (5−grau) | nível | obstrução | verde |
|---|---|---|---|---|---|---|---|---|---|---|
| RH | True | — | False | False | False | 1 | 4 | bridged | produtorPendente | False |
| Beal | True | — | False | False | False | 1 | 4 | bridged | produtorPendente | False |
| NS | False | L1 (CLOSED) | False | False | False | 1 | 4 | bridged | produtorPendente | False |
| PNP | False | L2 (CLOSED) | False | False | False | 1 | 4 | bridged | produtorPendente | False |
| Hodge | False | L3 (NAO_EXISTE_NA_MATHLIB) | False | False | False | 0 | 5 | typed | modeloIncompleto | False |
| BSD | False | L4 (PARTE_DO_POSTO_NO_KERNEL) | False | False | False | 1 | 4 | typed | modeloIncompleto | False |
| YM | False | L5 (NAO_EXISTE_NA_MATHLIB) | False | False | False | 0 | 5 | typed | modeloIncompleto | False |

## Vetor de exigências de Proved (0 não · 1 desconhecido · 2 sim; falta máxima = 28)

| Linha | enunciadoFixado | semHipoteses | quantificadores | dominio | dependenciasProvadas | semCircularidade | teoremaDeclarado | compila | axiomasPadrao | semSorryAxiom | tipoOficial | ligacaoFechada | fidelidadeSemantica | auditorRecalculou | falta |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| RH | 2 | 0 | 1 | 1 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 | 17 |
| Beal | 2 | 0 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 | 19 |
| NS | 2 | 0 | 1 | 1 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 | 17 |
| PNP | 2 | 0 | 1 | 1 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 0 | 17 |
| Hodge | 2 | 0 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 23 |
| BSD | 2 | 0 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 23 |
| YM | 2 | 0 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 23 |

`desconhecido` = exige revisão matemática que o gerador não faz (quantificadores, domínio, circularidade).

FINAL_ROOT verde: **False**
