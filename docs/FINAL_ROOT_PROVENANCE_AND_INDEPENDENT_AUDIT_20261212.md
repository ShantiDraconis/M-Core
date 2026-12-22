# Autoria, evidência e reprodução — M-Core

Escopo: registro técnico, não declaração de resolução de conjecturas nem decisão de autoria acadêmica. Um commit vincula a contribuição a fonte e data; a autoria intelectual e os papéis de coautores ou ferramentas precisam ser confirmados antes da submissão.

| Resultado | Material rastreável | Crédito e limite |
|---|---|---|
| Arquitetura de recuperação, índice e composição do M-Core | [Índice na revisão auditada](https://github.com/ShantiDraconis/M-Core/blob/976198e0b42d1e9ec7c6fb1fb364dc777adfdc53/docs/FINAL_ROOT_RECOVERY_INDEX.json) | Trabalho de projeto e integração de ShantiDraconis/M-Core; discriminar implementação, coordenação e prova por artefato. |
| Núcleo SU186 | [Identidade integral](https://github.com/ShantiDraconis/-m-core-mathematical-core/blob/main/Problems/Riemann/SU186-IntegratedKernelAttack.md) | Resultado em texto do projeto; não demonstra positividade global ou RH independente. |
| Riemann O1 | [Termo importado e ponte](https://github.com/ShantiDraconis/M-Core/blob/976198e0b42d1e9ec7c6fb1fb364dc777adfdc53/atk-kernel/ATK/Terminal/RH.lean) | Atribuir o teorema ao upstream indicado no arquivo; creditar o M-Core pela integração, não pela autoria da prova externa. |
| Navier–Stokes B3 | [Registro do kernel histórico](https://github.com/ShantiDraconis/M-Core/blob/4dd8dfb75e01cb50b1e26b97a84913f636bd5983/docs/FINAL_ROOT_HISTORICAL_KERNEL_B3_001.json) | Critério de explosão aceito no pin histórico, não a cota universal O3; reprodução no pin atual ainda necessária. |
| RH, B3 e Mordell–Weil | [Módulo de integração](https://github.com/ShantiDraconis/M-Core/commit/342b49aa6985d2e43de252022ae6f5d12a2f7aa4) | Termos tipados recuperados; não são três provas inéditas nem três certificados novos. |
| Auditor de axiomas | [Correção](https://github.com/ShantiDraconis/M-Core/commit/0d215f718456eddc98a521b4d7128ff515e074b1) | Teste local independente com logs sintéticos, não uma execução do kernel. |

## Teste independente do auditor (2026-12-12)

Base: `976198e0b42d1e9ec7c6fb1fb364dc777adfdc53`. SHA-256 do auditor original: `78d21c93dca5ad7fb2ff796502cbdf62082ccc05bd2bd0792e46aa919f4b52b2`. O original acertou 6/9; a versão corrigida, 9/9. O original tratava uma lista esperada vazia como sucesso e armazenava só uma indicação por nome, podendo ocultar indicações contraditórias. A correção recusa lista vazia e conjuntos de axiomas conflitantes para o mesmo teorema.

Matriz testada: relatório íntegro; declaração ausente; axioma não permitido; erro Lean; conflito com registro proibido antes e depois; lista vazia; duplicata concordante; conflito entre relatório com axioma e relatório sem axiomas. Resultados não elevam `FINAL_ROOT`.

## Divulgação

- **Artigo técnico:** relatar arquitetura, recuperação, transportes, testes de rejeição e fronteiras exatas; fornecer termo, assinatura, origem, SHA, dependências, log e comando reproduzível por reivindicação. Não reclamar prioridade bibliográfica só com um commit.
- **Emprego:** mostrar um episódio verificável de engenharia: converter uma auditoria que falhava aberta em uma checagem que rejeita evidência incompleta ou contraditória. A autoria da correção é assistida pelo Dot; descrever honestamente o papel de Tiago na direção, requisitos, revisão e decisão.
- **Prêmios:** o [Clay](https://www.claymath.org/millennium-problems/rules/) exige solução do enunciado oficial, publicação qualificada, pelo menos dois anos e aceitação geral. O [prêmio Beal](https://www.ams.org/about-us/governance/council-meetings/council-minutes0114.pdf#page=94) exige prova completa ou contraexemplo em publicação matemática respeitada com revisão. Integração de trabalho alheio, casos parciais e certificados do projeto não bastam.

Próxima validação: revisão limpa e fixada, executando o teste direcionado real do kernel; guardar o log bruto e exigir confirmação de tipos, axiomas e origem para cada termo. Não emitido certificado matemático nesta rodada.
