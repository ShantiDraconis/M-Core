# recuperado/externos

Arquivos de certificado, gate, registro e auditoria que estavam só em branches, PRs fechados ou históricos de outros repositórios públicos de ShantiDraconis e não existiam (pelo blob) na main do M-Core em 22/12/2026 (base d52388ac).

- Caminho: `recuperado/externos/<repo>/<ref de origem>/<caminho original>`.
- `INVENTARIO.tsv`: destino, repo, ref, commit da ref, último commit que tocou o arquivo, autor, data, caminho original, blob, bytes.
- Critério de seleção: caminho com final_root, terminal obligation, enunciados_congelados, certificad/certificate, cert/, gate, kernel audit, closed_math, verified_index, global verification, obligation ou registr; extensões de texto (.lean .json .md .py .sh .yml .yaml .tex .csv .tsv .txt .toml).
- Excluídos: blobs já presentes na main do M-Core, duplicatas entre repositórios (mantida a primeira ocorrência), binários, arquivos acima de 5 MB, repositórios não matemáticos.
- Retidos fora desta PR: arquivos cuja origem é repositório privado (o M-Core é público); a lista fica no relatório da tarefa até decisão do dono.
- São cópias de dados históricos: nenhum estado aqui vale como CLOSED_MATH sem certificado do kernel da main.
