# Compilação do PR #505 (LEGI-QC) no pino — resultado módulo a módulo

Pino: Lean 4.35.0, Mathlib 56a0058. Head do #505 compilado: 383186c8c (14 módulos em
`atk-kernel/ATK/LEGI/` + `ATKLEGI.lean`). Mesclado no main pelo #506 (06d1f53b), com as correções abaixo.
Verificado por este motor (Claude Duet), com `lean -o` por módulo, `leanchecker` e `#print axioms`.

| Módulo | Texto original do #505 | Depois da correção (main 06d1f53b) |
|---|---|---|
| Integral | falha em `recovery` (`constructor <;> try constructor …` deixa 4 metas de `ring` abertas) | passa: `refine ⟨?_, ?_, ?_, ?_⟩ <;> ring` |
| Residual | falha nos 6 teoremas (mesmo padrão de `constructor`) | passa: mesmo ajuste |
| Correspondence | passa | passa |
| GeneticLogic | passa | passa |
| GeneticReconstruction | passa | passa (`fiber_reconstruction`, `residual_contraction`) |
| Spectral | dependia de Residual | passa |
| Arithmetic | dependia de Residual | passa |
| HigherOrder | passa | passa |
| ClosureGate | passa | passa |
| ResidualSynthesis | passa | passa |
| CoupledResidual | passa | passa |
| Terminal | importava Evolution e QuantumCosmic | passa, sem esses dois imports |
| Evolution | falhava só pela dependência Integral; passa com o texto original | na árvore desde 31/12 como estrutura auxiliar, sem folha |
| QuantumCosmic | falhava só pelas dependências Residual/Spectral; passa com o texto original | na árvore desde 31/12 como estrutura auxiliar, sem folha |
| ATKLEGI (entrada) | — | passa |

Reconciliação com a contagem da outra frente (23 arquivos, 14 módulos, 55 declarações nomeadas, 40 teoremas):
os 14 módulos são os da tabela e todos estão no main; Evolution e QuantumCosmic como estrutura auxiliar.
Os 23 arquivos somam os 14 módulos, `ATKLEGI.lean`, `lakefile.toml` e os arquivos de `research/LEGI_LIER/`.

Axiomas de todos os módulos acima: só `propext`, `Classical.choice`, `Quot.sound` (`fiber_reconstruction`: só `propext`).
`leanchecker` nos módulos de ATK/LEGI: sem falha. Nenhum `sorry`, `axiom`, `native_decide`.

Leitura válida: a falha que a outra frente viu em `Integral.recovery` é real no texto original do #505 e não existe
mais no main, onde a prova foi trocada. Não é preciso recompilar o #505 original.

Nada disso é baixa: 0/11 folhas, FINAL_ROOT_CLASSICAL 0/7.
