# FINAL_ROOT — escopo operacional do M-Core

`FINAL_ROOT` com `scope: mcore.system.v1` atesta a versão operacional do indexador e dos controles do certificador. O relatório identifica o commit, discrimina os testes e sempre lista zero afirmações matemáticas certificadas. Ele não atesta o encerramento do inventário matemático, a completude do ecossistema nem a correção de todos os módulos.

Os problemas do Milênio, Beal e as suas pontes, hipóteses, produtores e provas não são condições deste escopo. O executor V2, o histórico, os certificados de teoremas e a fila de pesquisa permanecem intactos. Este escopo usa fontes matemáticas arquivadas somente como dados, sem promover o seu conteúdo.

## Reprodução

Em uma cópia limpa do commit, com Python 3/SQLite FTS5, Git, Bash e o Lean especificado em `atk-kernel/lean-toolchain`:

```sh
python3 scripts/final_root_system.py
```

O comando valida os hashes fixados, reconstrói o índice e testa a preservação de texto não verificado; verifica o analisador de axiomas; testa o fluxo do gate com ferramentas simuladas; e executa no Lean real uma prova trivial e os controles negativos existentes. Esse último passo não precisa de Mathlib, GRH ou `lake update`. Nenhuma prova das conjecturas é compilada neste comando.

`VERIFIED` (saída 0) exige que todos os controles passem. `FAILED` (1) indica uma falha; `PENDING` (2) indica uma verificação ainda não executada. Guarde o JSON resultante junto do commit para reprodução. Não trate um relatório simulado, um status de outra versão ou o certificado de um teorema como substituto.
