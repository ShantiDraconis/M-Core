# Núcleo gerador: universo legado reconciliado, 30/12/2026

**Escopo estrito:** mínimo finito relativo à extração de regras de Horn a partir de fontes, não prova de independência dos enunciados matemáticos nem fechamento do FINAL_ROOT. O Lean certifica o critério de minimalidade e as valorações do recorte de dependências; o verificador computacional confronta os modelos e a trilha de suficiência no grafo integral. A extração anterior por sintaxe não é um elaborador Lean.

- Histórico 97ba35db: 1.350 ocorrências reproduzidas, 1.282 regras lógicas distintas.
- Pin 3aff7a2e: 937 ocorrências reproduzidas, 908 regras lógicas distintas.
- Multiconjunto de ocorrências (mesma declaração e assinatura normalizada): 890 preservadas, 460 ausentes, 47 novas. 449 das ausentes mantêm a assinatura mas mudaram de filtro; 3 alterações de hipótese, 6 de conclusão, 2 não localizadas pelo leitor.
- Regras lógicas distintas: 861 em comum, 421 apenas históricas, 47 apenas atuais. As duplicidades explicam a diferença entre contagem de ocorrências e conjunto.
- 158 ocorrências históricas recuperadas + 59 ocorrências de extração atual nos 32 módulos com declarações readmitidas; 35 módulos verificados pelo leanchecker incluindo dependências/replays, 205 declarações auditadas, 64 fatos adicionais auditados. Retomada opt-in por SHA integral do fecho de imports e certificado de auditoria, não por desativação do filtro.
- 10 arestas novas **tipadas** (não provas dos geradores): Beal ↔ residual / FLT; BSD posto clássico ↔ ramos / continuação; PNP ↔ SAT fora de P sob Cook–Levin explícito.
- Universo recuperado: 937 + 217 + 10 = 1.164 regras, 23 átomos-alvo admissíveis fixados. Restam 302 ocorrências históricas ausentes, 291 das quais barradas pelo filtro; nenhuma restaurada sem evidência.
- Mínimo no grafo de 937: 19; no mesmo grafo com os 10 transportes: 15; depois da recuperação: 15, com quatro conjuntos mínimos. As 15 valorações antigas não sobreviveram como estavam; 15 novos modelos separadores validados e rechecados no Lean. HornMinimumCanonical20261230.minimum_cardinality verifica o mínimo **do recorte finito**, com cota inferior pelos blocos disjuntos necessários e cota superior pela trilha.
- GERADORES.json: separa produtores matemáticos, pontes, rota forte/legada e três modelos/parâmetros. A aridade de 15 do consumidor atual coincide numericamente mas é outra questão.

Reprodução a partir do checkout: python3 -I atk-kernel/mcnf/fechamento_equivalencia.py --recovery-cert registro/nucleo_gerador_20261230/RECOVERY_FILTER_CERTIFICATE.json --export-horn /tmp/horn.json. O conjunto de chaves dos fatos e as regras extraídas coincidiram integralmente com o universo recuperado antes das dez arestas explícitas tipadas; o certificado registra os hashes. minimo_gerador_horn.py HORN_CANONICAL_1164.json MINIMUM.json recalcula a busca exata. O arquivo de cota inferior é reprodutível por emit_minimum_lean_certificate.py com o relatório. HornSliceSoundness.backward_slice_generation_iff dá o critério formal do recorte.

**Registro mestre: 448 pendências, zero baixas. FINAL_ROOT 0/7.** Sem custo adicional.
