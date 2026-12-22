# Estrutura elan/Lake para rodar o ATK

1. `bash scripts/elan/instalar_elan.sh` — instala elan e o toolchain de `lean-toolchain` (hoje `leanprover/lean4:v4.34.1`).
2. `bash scripts/elan/rodar_tudo.sh` — `lake exe cache get`, `lake build`, compila cada rascunho Lean isolado,
   roda `scripts/status_calculado.py --rodar` (o auditor) e todos os agentes, gravando logs em `mcnf/logs/`.
   `--sem-build` pula cache e build.

Pré-requisitos: Python 3, Node (só para `agentes_pesquisa.mjs`), ~8 GB de disco e rede para github.com / releases.lean-lang.org.
O build completo do Mathlib sem cache é longo; `lake exe cache get` evita isso.
Os rascunhos em `mcnf/rascunhos_lean/` (MCoreRHBridge, MCoreProducersExpr, MCoreFalta, MCoreClosure) e os `.lean` de `mcnf/`
foram escritos SEM compilador: falhas esperadas são nomes de lemas; mande os logs e eu corrijo.
Não há workflow de CI novo (custo): rode localmente, em Codespaces ou em máquina própria.
