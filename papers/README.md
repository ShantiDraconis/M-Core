# M-Core expository papers (draft v1, 2026-12-21)

Three short papers that explain the formal content of M-Core to mathematicians. Each cites, for
every result, the Lean declaration, the file, its git blob id at snapshot `613035d`, and the
recorded kernel build. **None of them claims a proof of an open problem**: open statements are
stated as open, conditional statements as conditional.

| PDF | Title | Pages | Main sources |
|---|---|---|---|
| [`pdf/01-final-root.pdf`](pdf/01-final-root.pdf) | FINAL_ROOT: a kernel-checked closure criterion and a no-null status discipline | 9 | `lean/MCore/GlobalVerification.lean`, `atk-kernel/ATK/FinalRootSpec.lean`, `ClosedMathReal.lean`, `scripts/obligations.json`; addendum: `ClosureLinks.lean`, `UnifiedPolarity.lean`, `ResidualResolution.lean`, PR #232 (`FinalRootDirect*.lean`, `ModelFidelity.lean`, `AxiomaticRoot.lean`), `01-final-root/OutcomeClassical.lean` |
| [`pdf/02-veritas.pdf`](pdf/02-veritas.pdf) | Evidence vectors with a friction field: a kernel-checked nine-valued bilattice extending Belnap–Dunn (with wheels, exact points and the eight-axis product) | 9 | `02-veritas/Veritas_lote003.lean` (from `mcnf/trabalho/lote-003/MC05.json`); `ATK/PontoExato.lean`, `mcnf/eixos.py`, `registro/EIXOS.json` from open PR #222; `ATK/VeritasWheel.lean` from open PR #228 |
| [`pdf/03-rh-criteria.pdf`](pdf/03-rh-criteria.pdf) | The Nyman–Beurling–Báez-Duarte criterion in both directions, Bohr–Landau, and the conditional routes | 5 | `BaezDuarteBridge.lean`, `NecessidadeRH.lean`, `BLProva.lean`, `NSCriterio.lean`, `CookLevinNP.lean` |

## Livro (rascunho, 22/12/2026)

[`pdf/04-livro.pdf`](pdf/04-livro.pdf) — *M-Core: formalização dos sete problemas por todas as
frentes* (português). Uma parte por problema (RH, P vs NP, NS, YM, BSD, Hodge, Beal) e, dentro de
cada parte, um capítulo por frente: lógica (redução, contradição, transferência), classe lógica e
independência, convergência e FDE, refutações; cada parte termina com a lacuna exata de `w_i`.
Fonte em `04-livro/`. O Apêndice A é gerado por `04-livro/gerado/gen_decls.py`: confere cada
declaração citada contra o código e registra a saída de `#print axioms` de um `lake build` local
(`make livro-axiomas`). Nenhuma afirmação de solução clássica: `FINAL_ROOT_CLASSICAL` continua 0/7.

## Status vocabulary

The papers use the project's eight states (no null): `OPEN_MATH`, `PARAMETER_UNRESOLVED`,
`WITNESS_REQUIRED`, `PROOF_REQUIRED`, `VERIFICATION_REQUIRED`, `REFUTED`, `VERIFIED`,
`CLOSED_MATH`. A result is called `VERIFIED` only if it appears with standard axioms in a build
record committed to the repository for its current content:

* `atk-kernel/audits/auditoria_axiomas.tsv` (commit `f21df9b`, 2026-10-22, 7135 theorems);
* `atk-kernel/audits/port_v4_35_certificado.md` (commit `8fd79d7`, 2026-12-09, Lean 4.35.0,
  503/503 modules).

`GlobalVerification.lean`, `FinalRootSpec.lean`, the Veritas file, `PontoExato.lean` (PR #222) and `VeritasWheel.lean` (PR #228) have no such record and are
reported as `VERIFICATION_REQUIRED`. No Lean build was run to write these papers.

## Building

```
cd papers
make            # latexmk for each paper, then copies the PDFs to pdf/
make tables     # regenerates the operation tables of paper II
```

`02-veritas/Veritas_lote003.lean` is a byte-for-byte extraction of the Lean field of `MC05.json`
(SHA-256 `22740632564eba5a8aaacb8e05468eef23315395924a0407267c9dfebdc070f8`). It uses only the
Lean core library and can be checked with `lean Veritas_lote003.lean` under Lean 4.35.0.

## Authorship

The author block is defined once, in `common/mcore-paper.sty` (`\mcoreauthor`, `\mcoreorcid`).
It currently uses the name and ORCID already listed in `CITATION.cff`.

## Not done

Nothing has been submitted or published (no Zenodo, arXiv or journal). That step waits for the
author's decision.
