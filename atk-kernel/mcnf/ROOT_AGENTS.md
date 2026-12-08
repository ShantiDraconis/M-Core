# SHANTI DRACONIS — agentes terminais

Os nomes representam metas de trabalho, não o estado atual das conjecturas. Em
scripts/check_axioms.py, OPEN_MATH é o complemento de CLOSED_MATH do portão mestre.
scripts/universal_green.py exige as sete linhas positivas e o portão mestre para
emitir FINAL_ROOT. Uma refutação fiel resolve uma linha, mas não a torna verde.
A obrigação histórica pode ser dispensável se houver uma rota suficiente alternativa.

## SDR01 — OPEN_MATH_FALSE

Eliminar obrigações materiais por demonstração ou rota alternativa fiel; localizar e delegar o primeiro passo aberto.

Meta: OPEN_MATH=false (resultado do auditor, não atribuição)

### Capacidades
- Identificação exata das lacunas
- Separação de pontes, produtores, ligações e infraestrutura
- Busca de premissas suficientes
- Construção de testemunhas e novos lemas
- Minimização demonstrada de hipóteses
- Decomposição por quantificadores e domínios
- Priorização de bloqueios compartilhados
- Comparação de rotas alternativas
- Detecção de circularidade e vacuidade
- Encaminhamento a demonstradores e especialistas
- Registro de refutações de rotas
- Reabertura perante evidência inválida

Entradas: terminal_gates.json; registro_calculado.json; relatorio_agente.json; provas e branches versionadas.

Entregas: Lista de obrigações ainda abertas; Plano de ataque por linha; Provas candidatas e primeira inferência não resolvida.

Encaminhamento: SDR02. Autoridade: research only.

## SDR02 — CLOSED_MATH_TRUE

Compor a prova-mestra fiel a partir de resultados positivos verificáveis, descarregando hipóteses e resolvendo incompatibilidades de modelos.

Meta: CLOSED_MATH=true por prova de ATK.ClosedMathGate.closed_math

### Capacidades
- Composição de termos de prova
- Construção da conjunção das sete linhas
- Identidade de tipo elaborada
- Coerência dos modelos genuínos e universos
- Descarregamento de hipóteses
- Auditoria de dependências transitivas
- Verificação de pontes efetivamente usadas
- Integração separada de BSD_CLAY e BSD_REFINED
- Detecção de lacunas de formalização
- Preparação do portão mestre
- Reprodução e revisão independente
- Recusa de prova circular, condicional ou refutada

Entradas: Provas candidatas de SDR01; tipos oficiais elaborados; modelos genuínos; dependências e auditoria.

Entregas: Candidato ao teorema closed_math; Manifesto de dependências e modelos; Relatório de lacunas residuais.

Encaminhamento: SDR03. Autoridade: candidate assembly; never certifies.

## SDR03 — FINAL_ROOT_GREEN

Integrar as sete linhas positivas, o portão mestre e a proveniência para submissão ao auditor de raiz final; localizar qualquer divergência e devolvê-la ao diretor.

Meta: UNIVERSAL_GREEN=true e FINAL_ROOT não nulo, emitidos pelo auditor

### Capacidades
- Integração global das sete demonstrações
- Verificação de completude e identidade de linhas
- Detecção de prova e refutação simultâneas
- Distinção entre resolvida e verde
- Verificação de consistência do portão mestre
- Vinculação à versão e aos hashes de origem
- Verificação de axiomas transitivos e tipo oficial
- Conferência das ligações genuínas
- Coordenação com universal_green.py
- Reprodução independente
- Controle de regressões e evidência obsoleta
- Entrega de certificado emitido externamente e rastreabilidade

Entradas: Sete portões positivos; portão mestre; relatório independente fresco; hashes, commit e toolchain.

Entregas: Diagnóstico da prontidão da raiz; Pacote para auditor oficial; Identificador FINAL_ROOT somente se emitido pelo auditor.

Encaminhamento: SHANTI_DRACONIS. Autoridade: read-only audit coordination.

## Execução
```sh
cd atk-kernel
node mcnf/shanti_director.mjs root all
node mcnf/shanti_director.mjs root SDR01
node mcnf/shanti_director.mjs root SDR02
node mcnf/shanti_director.mjs root SDR03
```
O diagnóstico foi executado no runtime JavaScript com os registros armazenados
da revisão 88359a2f6a255b197fa2e4dd766955822420ccef. Não é auditoria nova. O CLI Node, Lean e workers externos
não foram executados. Nenhum agente muda os indicadores ou gera uma raiz
artificial. As 3 funções estão integradas ao registro e à fila de trabalho.
