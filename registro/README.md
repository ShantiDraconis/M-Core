# Registro compartilhado do ecossistema Shanti Draconis

Memória que não depende de nenhuma IA: qualquer agente (Claude, ChatGPT, os agentes do Railway) lê daqui e
retoma de onde o outro parou.

| arquivo | conteúdo |
|---|---|
| GLOBAL_STATE.json | estado atual, alvo FINAL_ROOT e as 14 lacunas com V/F/C/N |
| AGENT_TASK_QUEUE.json | fila com dependências |
| BLOCKERS.json | impedimentos e quem resolve |
| EVIDENCE_REGISTRY.json | só o que tem verificação reproduzível |
| FAILED_ATTEMPTS.json | caminhos descartados e por quê |
| AGENT_HANDOFF.json | transferências entre agentes |
| RESOURCE_BUDGET.json | limites de computação e custo |
| DISCOVERY_REGISTRY.json | descobertas e hipóteses |
| OPPORTUNITIES.json | oportunidades (nada sai sem aprovação) |
| DECISION_REGISTRY.json | decisões e quem as tomou |

## Alvo
`FINAL_ROOT (SReal H Y c f pr e)` é habitado **exatamente** quando os metadados e `Lacunas H Y` valem
(`ATK.FinalRootSpec.final_root_real_nonempty_iff`). A testemunha ⟨I, v⟩ é tão difícil quanto as 14 lacunas.

## Confronto
1. **A, construção**: propõe prova.
2. **B, refutação**: procura contraexemplo, hipótese oculta, binder descartado.
3. **C, reconstrução**: outro provedor refaz a prova sem ver a de A.
4. **Lean**: `verificar_lean.mjs`, `#print axioms` só com propext, Classical.choice, Quot.sound.
5. **Auditoria**: compara A, B, C e o kernel; registra em EVIDENCE ou FAILED_ATTEMPTS.

Consenso entre IAs não é validação. Só o kernel move um vetor.

## Regras
- Gastos, merges, publicação e qualquer ação irreversível pedem aprovação do usuário (DECISION_REGISTRY).
- O ciclo do Railway regrava `/data/agentes/registro/GLOBAL_STATE.json`; sessões com acesso de escrita sincronizam aqui.
