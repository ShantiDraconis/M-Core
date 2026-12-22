# CERTIFICADO DE PROVA — Convergência Operacional

**Harappan ↔ Fonologia ↔ Motivos ↔ Projeção 20–440 Hz**

## 1. Identidade

* **Projeto**: `oral-substrate-br` (phoneme-sigil-bridge framework)
* **Autor**: Tiago (ShantiDraconis)
* **Versão do certificado**: `v1.0.0`
* **Data (UTC)**: 2026-02-08T01:32:00Z
* **Repositório**: https://github.com/ShantiDraconis/Oral-substrate-br

## 2. Escopo da Prova

Este certificado garante reprodutibilidade dos seguintes resultados:

* **(A)** Distribuição de frequência do corpus Harappan (sinais e n-gramas)
* **(B)** Distribuição de micro-unidades fonéticas por família linguística (Tupi, Yorùbá, NA)
* **(C)** Distribuição de motivos arqueológicos brasileiros (espiral, grade, cruz, etc.)
* **(D)** Projeção de distribuições no eixo 20–440 Hz por mapeamento monotônico definido
* **(E)** Comparação de métricas (entropia, cauda longa, terminalidade)

## 3. Premissas e Limites

### O que este trabalho PROVA:
* Existência de padrões operacionais convergentes entre sistemas simbólicos
* Métricas quantificáveis de distribuição e estrutura
* Métodos reprodutíveis de comparação funcional

### O que este trabalho NÃO alega:
* **NÃO há alegação de parentesco linguístico comprovado** entre Harappan e línguas modernas
* Projeção 20–440 Hz é **ferramenta analítica** (não reconstrução histórica de afinação)
* Hipóteses de difusão intercontinental são marcadas como **nível D** e não afetam a prova A–E
* **NÃO afirmamos** que "Harappan virou chinês" ou rotas definitivas Viking→América

## 4. Artefatos Versionados

### Dados primários:
* `data/harappan/signlist.yml` - Inventário de 417 sinais base + variantes
* `data/harappan/variants.yml` - Camadas de mutação histórica
* `data/harappan/system_properties.yml` - Propriedades do sistema
* `data/harappan/classes.yml` - Classes funcionais (operadores, fechos, validadores)

### Dados linguísticos:
* `data/languages/tupi_ancient/phonemes.ipa.csv` - Inventário fonético Tupi
* `data/languages/yoruba/phonemes.ipa.csv` - Inventário fonético Yorùbá
* `data/languages/north_america/*/phonemes.ipa.csv` - Famílias da América do Norte

### Micro-unidades:
* `data/micro_units/io.yml` - Unidade "IÔ" e variantes
* `data/micro_units/sh.yml` - Unidade "SH" e variantes
* `data/micro_units/ka.yml` - Unidade "KA" e variantes
* `data/micro_units/ra.yml` - Unidade "RA" e variantes
* `data/micro_units/nu.yml` - Unidade "NU" e variantes

### Motivos arqueológicos:
* `data/motifs/spiral/*.yml` - Catálogo de espirais por corpus regional
* `data/motifs/grid/*.yml` - Catálogo de grades
* `data/motifs/cross/*.yml` - Catálogo de cruzes

### Análises:
* `analysis/frequency/*.md` - Análises de frequência
* `analysis/convergence/*.md` - Análises de convergência operacional

## 5. Definição do Mapeamento 20–440 Hz

### Parâmetros:
* **f_min** = 20 Hz (limite inferior audível)
* **f_max** = 440 Hz (A4, referência moderna de afinação)
* **Escala**: logarítmica (evita dominância de símbolos muito frequentes)

### Função de mapeamento:

```
f(x) = f_min + (f_max - f_min) × [(log(p(x)) - log(p_min)) / (log(p_max) - log(p_min))]
```

Onde:
* `p(x)` = frequência relativa do símbolo/unidade (0–1)
* `p_min` = frequência mínima observada no corpus
* `p_max` = frequência máxima observada no corpus
* `log` = logaritmo natural (ln)

### Justificativa:
* **440 Hz** é escolhido como **âncora de escala visual e analítica**, não como alegação histórica
* O mapeamento é **monotônico** e **reprodutível**
* Permite comparação de "assinaturas espectrais" entre corpora diferentes
* **NÃO implica** que Harappan tinha conceito de Hz ou afinação A4

## 6. Procedimento Reprodutível

### Passo 1: Validação
```bash
python src/validate/validate_schemas.py
python src/validate/validate_tags.py
python src/validate/validate_claims.py
```

### Passo 2: Cálculo de Frequências
```bash
python src/frequency/ngram_harappan.py
python src/frequency/micro_unit_counter.py
python src/frequency/motif_counter.py
```

### Passo 3: Cálculo de Métricas
```bash
# Entropia, terminalidade, n-gramas
python src/analysis/calculate_metrics.py
```

### Passo 4: Projeção 20-440 Hz
```bash
python src/analysis/frequency_projection.py
```

### Passo 5: Comparação e Relatórios
```bash
python src/reports/build_tables.py
python src/reports/export_markdown.py
```

## 7. Hashes de Integridade

### Sistema de manifesto:
* **Arquivo**: `MANIFEST.json`
* **Algoritmo**: SHA-256
* **Escopo**: Todos os arquivos em `data/`, `REGISTRY/schemas/`, `analysis/`

### Hashes (a serem calculados):
* Hash do manifesto: `SHA256: [a ser calculado]`
* Hash do pacote de dados: `SHA256: [a ser calculado]`
* Hash do relatório final: `SHA256: [a ser calculado]`

### Verificação:
```bash
python src/validate/verify_manifest.py
```

## 8. Níveis de Evidência

Todo claim neste trabalho é classificado:

* **A** = Fonte primária / dados / gramática reconhecida
* **B** = Fonte secundária + coerência forte
* **C** = Hipótese plausível, precisa teste
* **D** = Especulação criativa (permitido, mas marcado e isolado)

### Regra de ouro:
* Claims A-C podem aparecer nos resultados principais
* Claims nível D ficam em `analysis/hypothesis/` separados

## 9. Métricas de Validação

### Para Harappan:
* **Entropia (H)**: Mede diversidade do inventário
* **Concentração (Gini)**: % de uso dos top-10 sinais
* **Cauda longa**: Percentil 90-99 de sinais raros
* **Terminalidade**: % de ocorrências em posição final

### Para Línguas:
* **Inventário fonético**: Tamanho e features (IPA)
* **Estrutura silábica**: Templates (CV, CVC, V, N...)
* **Tonalidade/Nasalidade**: Presença funcional
* **Micro-unidades**: Frequência e função pragmática

### Para Motivos:
* **Distribuição regional**: Frequência por corpus
* **Co-ocorrência**: Motivos que aparecem juntos
* **Complexidade**: Variantes e elaborações

## 10. Assinatura

* **Assinatura do autor**: Tiago (ShantiDraconis)
* **Data de emissão**: 2026-02-08
* **Versão**: v1.0.0
* **Status**: Em desenvolvimento / Prova em construção
* **Próxima revisão**: Após inclusão de dados completos

---

## Apêndice A: Checklist de Completude

Veja `PROOF_CHECKLIST.yml` para checklist detalhado de validação.

## Apêndice B: Ameaças à Validade

Veja `docs/threat-model.md` para análise de riscos e como evitar pseudociência.

## Apêndice C: Metodologia Completa

Veja `docs/metodologia.md` para detalhes completos do método científico aplicado.

---

**Licença**: MIT  
**Código aberto**: Sim  
**Dados abertos**: Sim (com atribuição de fontes)  
**Reprodutível**: Sim (veja seção 6)
