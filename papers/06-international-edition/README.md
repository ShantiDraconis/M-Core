# International edition (English) — ten volumes and executive presentation

Generated from the repository; nothing here is a proof certificate. Classical closure at the
pinned commit: **0/7**. No institution has agreed to take part.

| PDF | Title |
|---|---|
| `pdf/presentation.pdf` | Executive presentation (10 slides) |
| `pdf/vol01-invitation.pdf` | 01 Institutional invitation |
| `pdf/vol02-foundations.pdf` | 02 Mathematical foundations |
| `pdf/vol03-operators.pdf` | 03 Operators and number classes |
| `pdf/vol04-geometry.pdf` | 04 Multidimensional geometry |
| `pdf/vol05-seven-problems.pdf` | 05 Seven mathematical problems |
| `pdf/vol06-evidence.pdf` | 06 Evidence and reproducibility |
| `pdf/vol07-human-ai.pdf` | 07 Collaboration between humans and AI |
| `pdf/vol08-school.pdf` | 08 International research school (proposal) |
| `pdf/vol09-earth-ocean-moon.pdf` | 09 Earth–Ocean–Moon (plan) |
| `pdf/vol10-funding.pdf` | 10 Funding and development (plan) |

Page counts and SHA-256 of every PDF: `pdf/MANIFEST.md`, `pdf/MANIFEST.json`, `pdf/SHA256SUMS`.

Every volume separates three kinds of material in coloured boxes: kernel-checked mathematics
(green), research proposals (blue) and applications or plans (orange).

## How the numbers are produced

1. `../mapa-enunciados/gen_mapa.py` maps every statement of the eleven expository PDFs
   (papers 01–03, the book, the seven solution articles) to its Lean declaration and kernel state.
2. `gen_data.py` reads that map and the registries (`atk-kernel/FINAL_ROOT/FINAL_ROOT.json`,
   `registro/*.json`, `atk-kernel/audits/*`) and writes `generated/*.tex`.
3. `make` builds the PDFs with `latexmk` and runs `manifest.py`.

```
cd papers/mapa-enunciados && python3 gen_mapa.py
cd ../06-international-edition && make
```

Requires TeX Live with `latexmk`, `texlive-latex-extra`, `texlive-science`, `texlive-pictures` and
`poppler-utils` (for `pdfinfo`). No Lean build is run.
