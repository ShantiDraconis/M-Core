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

## Evidência dos três juízes (valor · motivo)

- RH.quantificadores: 1 — sem arquivo do portão
- RH.dominio: 1 — sem arquivo do portão
- RH.semCircularidade: 1 — sem arquivo do portão: grafo da linha não pode ser construído
- Beal.quantificadores: 1 — sem arquivo do portão
- Beal.dominio: 1 — sem arquivo do portão
- Beal.semCircularidade: 1 — sem arquivo do portão: grafo da linha não pode ser construído
- NS.quantificadores: 1 — sem arquivo do portão
- NS.dominio: 1 — sem arquivo do portão
- NS.semCircularidade: 1 — sem arquivo do portão: grafo da linha não pode ser construído
- PNP.quantificadores: 1 — sem arquivo do portão
- PNP.dominio: 1 — sem arquivo do portão
- PNP.semCircularidade: 1 — sem arquivo do portão: grafo da linha não pode ser construído
- Hodge.quantificadores: 1 — sem arquivo do portão
- Hodge.dominio: 1 — sem arquivo do portão
- Hodge.semCircularidade: 1 — sem arquivo do portão: grafo da linha não pode ser construído
- BSD.quantificadores: 1 — sem arquivo do portão
- BSD.dominio: 1 — sem arquivo do portão
- BSD.semCircularidade: 1 — sem arquivo do portão: grafo da linha não pode ser construído
- YM.quantificadores: 1 — sem arquivo do portão
- YM.dominio: 1 — sem arquivo do portão
- YM.semCircularidade: 1 — sem arquivo do portão: grafo da linha não pode ser construído

## Declaração (regra única)

- RH: Unresolved — distância > 0: semHipoteses, quantificadores, dominio, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, auditorRecalculou; arquivo do portão não existe; teorema do portão ausente/sem OK no TSV; auditor não recalculou (status_calculado.py --rodar)
- Beal: Unresolved — distância > 0: semHipoteses, quantificadores, dominio, dependenciasProvadas, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, auditorRecalculou; arquivo do portão não existe; teorema do portão ausente/sem OK no TSV; auditor não recalculou (status_calculado.py --rodar)
- NS: Unresolved — distância > 0: semHipoteses, quantificadores, dominio, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, auditorRecalculou; arquivo do portão não existe; teorema do portão ausente/sem OK no TSV; auditor não recalculou (status_calculado.py --rodar)
- PNP: Unresolved — distância > 0: semHipoteses, quantificadores, dominio, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, auditorRecalculou; arquivo do portão não existe; teorema do portão ausente/sem OK no TSV; auditor não recalculou (status_calculado.py --rodar)
- Hodge: Unresolved — distância > 0: semHipoteses, quantificadores, dominio, dependenciasProvadas, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, ligacaoFechada, fidelidadeSemantica, auditorRecalculou; arquivo do portão não existe; teorema do portão ausente/sem OK no TSV; auditor não recalculou (status_calculado.py --rodar)
- BSD: Unresolved — distância > 0: semHipoteses, quantificadores, dominio, dependenciasProvadas, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, ligacaoFechada, fidelidadeSemantica, auditorRecalculou; arquivo do portão não existe; teorema do portão ausente/sem OK no TSV; auditor não recalculou (status_calculado.py --rodar)
- YM: Unresolved — distância > 0: semHipoteses, quantificadores, dominio, dependenciasProvadas, semCircularidade, teoremaDeclarado, compila, axiomasPadrao, semSorryAxiom, tipoOficial, ligacaoFechada, fidelidadeSemantica, auditorRecalculou; arquivo do portão não existe; teorema do portão ausente/sem OK no TSV; auditor não recalculou (status_calculado.py --rodar)

`desconhecido` = exige revisão matemática que o gerador não faz (quantificadores, domínio, circularidade).

FINAL_ROOT verde: **False**
