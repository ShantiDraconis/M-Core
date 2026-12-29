# Motor de pesquisa demonstrativa (rotas 3 e 4)
O runner recebe uma obrigação fechada de Lean, o arquivo original com Git blob, o tipo do consumidor e a aplicação explícita, quando aplicável. Gera tentativas de prova e refutação com produtores tipados e táticas limitadas. Também aceita candidatos escritos pela frente de investigação matemática. Não inventa hipóteses intermediárias e não declara conjecturas resolvidas por falha de uma tática.

- published: investigação de matemática já publicada. A referência identifica o alvo; o texto publicado não é um termo Lean. Um agente deve formalizar os passos que ainda faltam, e o runner aceita apenas a prova efetivamente compilada.
- new: exploração de prova/refutação de uma proposição em aberto. Tentativas limitadas de rfl, omega, decide e composição tipada em ambas as polaridades. Quando o método falha, cria-se uma nova tentativa matemática com o mesmo alvo.
- KERNEL_OK_CONSUMER_EXACT: candidato p : H, consumidor de tipo exato construído com p, ambos reimportados separadamente e auditados. KERNEL_PROOF_ONLY: candidato ao tipo H passou mas não se verificou o consumidor. KERNEL_REFUTED_EXACT: termo de ¬H, não refutação automática da conjectura que usava H. OPEN: nenhum termo aprovado. Nenhum estado altera o ledger automaticamente.

## Execução
Use o checkout do M-Core e o pin Lean/Mathlib, com os imports disponíveis em LEAN_PATH. A lista research_tasks_portable.json usa caminhos relativos ao checkout. O valor --fingerprint deve identificar o manifesto e os artefatos transitivos verificados.

    python pesquisa/motor_goals/research_engine.py pesquisa/motor_goals/research_tasks_portable.json --lean /path/to/lean --workdir /path/to/workspace --fingerprint PIN_AND_TRANSITIVE_MANIFEST_SHA256 --timeout 15

O motor reusa tentativa idêntica só se a chave de conteúdo e todos os hashes dos arquivos de evidência forem iguais; uma mudança de candidato, código, fonte ou ambiente exige nova verificação. Os alvos sem candidato recebem tentativas automáticas nas duas polaridades. A restrição lexical é um filtro de integridade de código de pesquisa confiável, **não** uma sandbox para código não confiável.

Resultados da primeira rodada real: três consumidores históricos (804, 805, 1092) revalidados, FLT(19) reproduzido, cinco objetivos abertos. Essas reproduções não são novas baixas. A linha 1569 é um resultado independente material produzido pelo agente de prova, com certificado próprio. Newman, de Bruijn e Rodgers–Tao continuam faltando nesta formalização. Nenhuma garantia de resolver uma conjectura aberta.
