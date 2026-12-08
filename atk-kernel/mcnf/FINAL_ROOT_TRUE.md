# FINAL_ROOT_TRUE — SDX12

Planejar ações verificáveis para obter a raiz final não nula, priorizando evidência material disponível, não distância do checklist.

- Comparar branches e provas externas fixadas
- Priorizar integração de prova existente sobre buscas repetidas
- Separar dependência externa, prova original, compilação e certificação
- Classificar bloqueios de infraestrutura e de matemática
- Não inferir dificuldade a partir da contagem de itens
- Delegar próxima ação concreta com critério de sucesso
- Reavaliar após novos resultados

PR #203 (87b27a785f293625cbc25ebb605a11b7b90d6a9c) imports an external RH result; this is not a new M-Core proof. No local compilation or independent kernel audit was performed here. The external dependency and its exact type must be checked; a local port/build is still pending.

The Beal probe previously admitted the universal residue witness (1,0,1). We now explicitly verify that witness and separately test all-unit residue classes. An all-unit exclusion gives only a divisibility restriction, not an unconditional exclusion. A finite collection of triples does not cover arbitrary exponents.

Commands: `node atk-kernel/mcnf/shanti_director.mjs final-root-plan`, `node atk-kernel/mcnf/shanti_director.mjs team probe`.

No CI triggered, no terminal flags modified. The modular function was executed in the JS tool runtime; Node CLI and Lean were not executed.
