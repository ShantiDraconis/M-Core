# Estado das linhas terminais — 2026-12-08

Fonte: `scripts/terminal_gates.json`, `audits/auditoria_axiomas.tsv` (7135 teoremas, 0 proibidos,
0 axiomas ATK) e `audits/status_calculado.md`. Nada aqui é inferido além desses arquivos.
O auditor (`lake build`, `status_calculado.py --rodar`) NÃO foi rodado nesta atualização.

`UNIVERSAL_GREEN = false` · `CLOSED_MATH = false` · `FINAL_ROOT = null` · 0 de 7 produtores materiais.

## Correção (substitui o resumo anterior "L1 a L5 faltam nas cinco")

| Linha | faithful | Ligação | Estado da ligação | Produtor que falta |
|---|---|---|---|---|
| RH | true | — | — | `Tendsto DN atTop (𝓝 0)` |
| Beal | true | — | — | `BealCompleto.ExclusaoResidualFinal` |
| NS | false | L1 | PROVADA_NO_KERNEL | `EnstrophyAPrioriBound M.ns` |
| P vs NP | false | L2 | PROVADA_NO_KERNEL | `SATNotInP M.cx M.sat` |
| Hodge | false | L3 | NAO_EXISTE_NA_MATHLIB | `MiddleCodimension M.hodge` |
| BSD | false | L4 | PARTE_DO_POSTO_NO_KERNEL | `RankOpen ∧ RefinedOpen` |
| YM | false | L5 | ausente da tabela de status | `ConstructiveYM4D M.ym` |

## Certificados que sustentam cada afirmação (auditoria de axiomas: `OK`, axiomas `propext`,
`Classical.choice`, `Quot.sound`, salvo indicação)

| Afirmação | Teorema | Axiomas |
|---|---|---|
| L1 (NS) ligada | `ATK.LigacaoNS.clayA_iff` | padrão |
| L2 (P vs NP) ligada | `ATK.ModeloPNP.fiel`, `ATK.ModeloPNP.fielL2` | padrão |
| RH ⇔ produtor | `ATK.NecessidadeRH.rh_iff_DN` | padrão |
| Beal ⇔ produtor | `ATK.BealCompleto.beal_teorema_completo` | padrão |
| BSD: posto = enunciado Clay | `ATK.BSDPortoes.clay_fiel` | padrão |
| BSD_FULL = CLAY ∧ REFINED | `ATK.BSDPortoes.full_iff` | nenhum |
| Regra do verde fiel | `ATK.FinalRoot.verde_fiel_iff` | padrão |

Certificados de CI em `certs/semantic_frontier/`:
- `ATK_SEMANTIC_FRONTIER_0OF7_GREEN_299eeda5.md` — `CERTIFIED_FRONTIER`, auditoria de fronteira
  semântica; **não** é prova de problema aberto.
- `ATK_ACCEPTED_SEMANTIC_7OF7_GREEN_f6c0d9fc.md` — `CERTIFIED_CONDITIONAL_UNIVERSE`: os 7
  habitantes semânticos existem **assumindo** as hipóteses aceitas; produtores incondicionais
  não são promovidos.

## O que cada certificado NÃO certifica

Nenhum deles prova RH, Beal, NS, P vs NP, Hodge, BSD ou YM. "7/7 GREEN" nesse certificado é
universo condicional, não fechamento.

## Portões (10 de refutação + 7 de prova)

Cada linha tem `ATK/Terminal/<Linha>.lean` e `<Linha>Refutacao.lean`. Nenhum existe hoje.
BSD só fecha com `BSDClay` e `BSDRefinada`.

## Ordem de trabalho

1. NS e P vs NP: só o produtor (ligação já provada).
2. Hodge, BSD, YM: ligação e produtor. YM exige antes a auditoria de fidelidade de O8
   (`conditional/F1_O8.md`: o `YMNucleo` é sombra do Clay).
3. RH e Beal: produtor e prova; fidelidade já `true`.

## Execução

Para rodar o kernel: `cd atk-kernel && lake build && python3 scripts/status_calculado.py --rodar`.
Requer Lean 4 + Mathlib (`lean-toolchain`); a sessão que gerou este arquivo não tinha toolchain.
