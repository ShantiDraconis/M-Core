# ShantiDraconis · Dez anexos de construção das testemunhas

Anexos W01–W10 para os livros existentes, sem substituí-los. Cada anexo separa a base recuperada, o argumento matemático e a obrigação que ainda resta. Os anexos não simulam provas terminais indisponíveis.

## O que foi verificado no Lean

- W03: equivalência entre LEXP e a existência de uma entrada de falha para cada máquina e relógio, no tipo ATK.
- W04: montagem dos quatro casos clássicos na assinatura B5 e contramodelo à suficiência da interface abstrata.
- W05: existência e cálculo do detector no modelo racional de coomologia de ℙ² × ℙ², incluindo a correção exata em um passo. A ponte geométrica está demonstrada em texto, não formalizada no módulo.

Os outros argumentos são demonstrações em texto, usando os resultados de partida identificados em cada anexo. Escopo: nenhuma das dez testemunhas terminais universais foi promovida. FINAL_ROOT_MATH continua NOT_VERIFIED.

## Reprodução

Use o checkout M-Core 931db9589ed9acd5d392684bfd0fa616b16f3639, com atk-kernel compilado, Lean 4.35.0 e Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. A partir de atk-kernel, rode lake env lean com o caminho absoluto de cada um dos arquivos .lean de source/. As saídas de #print axioms estão nos logs anexos. O manifesto contém hashes para os arquivos testados. Não é certificado terminal do ecossistema.

## Segunda rodada: provas nos capítulos

Foram verificados seis módulos novos, ligados a W01, W02, W06, W07, W08 (módulo compartilhado com W06), W09 e W10. W03–W05 preservam as verificações anteriores. Consulte cada capítulo para saber precisamente o que foi provado e qual hipótese ainda falta. Na reprodução, a regra de compilação acima vale para todos os nove módulos de source/. O manifesto atualizado registra os hashes dos arquivos atuais e não promove nenhuma obrigação terminal.
