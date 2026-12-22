# recuperado/externos

Arquivos de certificado, gate, registro e auditoria que estavam só em branches, PRs fechados ou históricos de outros repositórios públicos de ShantiDraconis e não existiam (pelo blob) na main do M-Core em 22/12/2026 (base d52388ac).

- Caminho: `recuperado/externos/<repo>/<ref de origem>/<caminho original>`.
- `INVENTARIO.tsv`: destino, repo, ref, commit da ref, último commit que tocou o arquivo, autor, data, caminho original, blob, bytes.
- Critério de seleção: caminho com final_root, terminal obligation, enunciados_congelados, certificad/certificate, cert/, gate, kernel audit, closed_math, verified_index, global verification, obligation ou registr; extensões de texto (.lean .json .md .py .sh .yml .yaml .tex .csv .tsv .txt .toml).
- Excluídos: blobs já presentes na main do M-Core, duplicatas entre repositórios (mantida a primeira ocorrência), binários, arquivos acima de 5 MB, repositórios não matemáticos.
- Origem privada: publicada em 22/12 por decisão do dono ("tudo o que ajudar na prova vai público com sha, commit e json"), depois de varredura de credenciais, e-mails, CPF, telefone e avisos de copyright; em 22/12 23:51 o dono pediu publicar também configurações de CI e projetos não matemáticos; `retidos` ficou vazio. Arquivos com dado pessoal entram como `versao_reescrita` com `blob_sha_original`.
- `INVENTARIO.json`: mesmo conteúdo do TSV mais `origem_privada`, totais e retidos.
- São cópias de dados históricos: nenhum estado aqui vale como CLOSED_MATH sem certificado do kernel da main.
