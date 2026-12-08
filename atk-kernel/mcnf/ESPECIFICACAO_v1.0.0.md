# MCNF — especificação de fechamento (rascunho 1.0.0)

Base: `audit/status-calculado-2026-12-08`. Escopo: especificação e auditoria. **Nenhuma camada fecha
problema aberto.** `UNIVERSAL_GREEN = false` · `CLOSED_MATH = false` · `FINAL_ROOT = null`.

Fontes: `scripts/terminal_gates.json`, `audits/auditoria_axiomas.tsv` (7135 teoremas OK, 0 proibidos),
`audits/ESTADO_LINHAS_TERMINAIS_2026-12-08.md`. O auditor NÃO foi rodado ao escrever isto.

## 1. Especificação congelada
- Estado das linhas e certificados: `audits/ESTADO_LINHAS_TERMINAIS_2026-12-08.md`.
- Registro em Lean: `mcnf/MCNF.lean` (`finalRoot_unresolved`, `green_requires_producer`).
- Regra UNIVERSAL_GREEN: portão compila, declara `theorem ... :=` sem hipóteses, só axiomas
  `propext`/`Classical.choice`/`Quot.sound`, sem `sorry`/`admit`/`axiom`, tipo definicionalmente igual
  ao enunciado oficial e, nas linhas paramétricas, ligação L1–L5 `CLOSED`.

## 2. Auditoria: o que cada certificado NÃO prova
| Certificado | Prova | Não prova |
|---|---|---|
| `LigacaoNS.clayA_iff` | ligação L1 do modelo ao enunciado | `EnstrophyAPrioriBound` |
| `ModeloPNP.fiel` | ligação L2 | `SATNotInP`; faltam `SAT ∈ NP` e NP-completude para chegar a `PneNP` |
| `NecessidadeRH.rh_iff_DN` | RH ⇔ `DN → 0` | `DN → 0` |
| `BealCompleto.beal_teorema_completo` | Beal ⇔ `ExclusaoResidualFinal` | `ExclusaoResidualFinal` |
| `BSDPortoes.clay_fiel`, `full_iff` | portão = enunciado Clay; FULL = CLAY ∧ REFINED | `RankOpen`, `RefinedOpen` |
| `FinalRoot.verde_fiel_iff` | a regra do verde fiel | que o verde vale |
| `ATK_ACCEPTED_SEMANTIC_7OF7_GREEN` | universo condicional (hipóteses aceitas) | produtores incondicionais |

`producer_equivalence = null` em NS, PNP, Hodge, BSD e YM: o produtor é caminho suficiente, sem
equivalência provada com o enunciado.

## 3. Estado por linha (`Unresolved` com causa)
| Linha | Causa | Ligação |
|---|---|---|
| RH | falta `Tendsto DN atTop (𝓝 0)` (equivale a RH) | n/a (`faithful`) |
| Beal | falta `ExclusaoResidualFinal` | n/a (`faithful`) |
| NS | falta `EnstrophyAPrioriBound M.ns` (lacuna G1–G4) | L1 provada |
| P vs NP | falta `SATNotInP M.cx M.sat` | L2 provada |
| Hodge | falta `MiddleCodimension M.hodge` | L3 inexistente |
| BSD | faltam `RankOpen`, `RefinedOpen` | L4 parcial |
| YM | falta `ConstructiveYM4D M.ym` | L5 ausente; auditar fidelidade de O8 antes |

Portões: 7 de prova e 7 de refutação (BSD tem ainda `BSDClay` e `BSDRefinada`); `ATK/Terminal/` não existe;
modelos em `terminal-templates/*.lean.tpl`.

## 4. Mudança de estado
`FINAL_ROOT` só deixa de ser `null` quando cada linha tiver portão de prova ou de refutação que passe
o auditor, recalculado sem edição manual do JSON (`faithful` é campo declarado, lido por
`universal_green.py`; editá-lo não prova nada).

## 5. Não feito
- Tag `mcnf-v1.0.0` e depósito de DOI: dependem de autorização do titular.
- "Arquivo DOI com 122 entradas / 1342 campos": não está neste repositório; não foi congelado.
- Compilação de `mcnf/MCNF.lean`: pendente de toolchain Lean.
