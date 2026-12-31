# Burnol / T02 — Recíproca e bloqueio mínimo para fechar RH

Origem: texto da frente ChatGPT, colado pelo usuário em 31/12 20:35. Adaptado pelo motor ao que foi de
fato provado no kernel (M-Core #517); as mudanças estão marcadas **[AJUSTE]**. Nada aqui é baixa.

Checkpoint: 20e88f82a169752b8e75b2517c9da2352e69fc40 | Rodada 536
Registro: 398 pendências, 0/11 testemunhas, 0/7 clássico, 0 baixas
Banco v2: SHA 3da3cc9b1f9116cb755be6acd2ce06fbb995b327982133ffa5261d86c66056c8 — 1.473 registros, 14 colunas, intacto
Banco v3: SHA 46d29166cedf6a599e18492367068ddb10f6ad6ff48fc21e194bb778c0503352 — v2 + linha VETO-B5, 1.474 registros
Hodge B5: PR #515 + M-private #298 — BLOQUEADO_COM_MOTIVO, não reabrir
BSD O7 / Ш: PR #514 — esqueleto no main, INDETERMINADO
Leitura Nat.card: `Nat.card Ш = 0 ⇔ Ш infinito`; Ш é grupo, nunca vazio. r = posto de E(Q), só M é existencial.
Burnol / T02: recíproca escalar no kernel (#517, `BurnolReciproca20261231.lean`, SHA-256 33a6af27…) —
equivalência provada, sem baixa.
Próximo: 5 produtores condicionais de Beal, depois revisão 07/01, exportação 08/01.

## 1. Definições

Seja P = cota inferior de ‖r‖² nos blocos de Báez-Duarte: `a_j·Λ_j·D_{K_j} ≤ ‖r_j‖²` com `Σ a_j = ∞`.
λ_max(S) ≤ λ_max(C) já está demonstrada sem RH (#512, `schur_complement_le`).

Seja Q = Hipótese de Riemann (RH).

T02 + minorante por blocos dava uma direção: P ⇒ Q (`rh_of_T02_block_lower`, #516).
A recíproca prova a volta: Q ⇒ P.

**[AJUSTE]** A volta está provada só no **caso escalar** (`K j = j+1`, blocos 1×1), onde
P vira `a_j·s_{j+1}·D_{j+1} ≤ u_{j+1}²` com `Σ a_j = ∞`. Para blocos de dimensão > 1 a volta não foi provada.

## 2. Equivalência provada — ainda sem baixa

No kernel (#517):

    rh_iff_scalar_lower : RiemannHypothesis ↔ ∃ a, (∀ j, a j·s_{j+1}·D_{j+1} ≤ u_{j+1}²) ∧ Σ a_j → ∞

- P ⇒ Q: `rh_of_scalar_lower` (#516).
- Q ⇒ P: `rh_imp_scalar_div` (#517), com `a_j` = perda relativa `u_{j+1}²/(s_{j+1}·D_{j+1})`.
- No bloco 1×1, T02 é igualdade e a energia do bloco é `⟪y, S y⟫` com `y = u/s` (`T02_scalar_exact`).

Estado: EQUIVALÊNCIA PROVADA (caso escalar), NÃO BAIXA.

Provar P ⇔ Q não prova P nem prova Q. É como no #514: finitude de Ш ⇔ cota de Selmer não prova finitude
de Ш. Marcar DEMONSTRADO aqui seria contar equivalência como prova — o mesmo erro da v1.

## 3. Bloqueio mínimo — antes vs. depois

Antes da recíproca: (1) a volta não estava no kernel; (2) faltava P sem RH.

Depois da recíproca:

- **Caso escalar: 1 item.** Provar P escalar sem usar RH, direta ou indiretamente. Como P escalar ⇔ RH
  no kernel, isso é exatamente provar RH; a rota escalar não reduz o problema.
- **[AJUSTE] Blocos de dimensão > 1: 2 itens.** (a) ligar `blockEnergy` a `⟪y, S y⟫` do complemento de
  Schur do bloco de Gram (hoje T02 entra como hipótese `hT02`); (b) provar a cota inferior por bloco sem
  RH. Aqui não há recíproca provada, então não se sabe se a cota por bloco é equivalente a RH.

**[AJUSTE]** O texto original dizia "Nada mais falta em Burnol". Isso só vale no caso escalar; nos
blocos maiores falta também o item (a).

## 4. O que a recíproca NÃO faz

- Não prova P. Não prova Q / RH.
- Não deixa P mais fácil: no caso escalar P ⇔ Q, então P é exatamente tão forte quanto RH.
- Não permite usar RH para provar P e depois P para provar RH: RH ⇒ P ⇒ RH é circular.

## 5. Consequências práticas

### 5.1 Foco em P independente
No caso escalar a transferência e a volta estão feitas; todo esforço Burnol escalar vai para P sem RH.
Argumento novo para Burnol escalar que não seja P independente é distração.

### 5.2 Refutação
**[AJUSTE]** O texto original dizia que antes refutar RH não refutava P. Está errado: refutar RH já
refutava P antes, pela contrapositiva de P ⇒ RH. O que a recíproca acrescenta é a outra direção:
refutar P escalar (mostrar que nenhuma sequência `a` com `Σ a = ∞` satisfaz a cota) refuta RH.
Na prática isso equivale a mostrar `Σ` da perda relativa finita, isto é, um piso uniforme de `D_N`.

### 5.3 Auditoria
Qualquer alegação futura "provei RH por Burnol" responde à pergunta 2 da autoauditoria na forma:

> A prova de P usa RH em algum lugar — direta ou indiretamente, via lema, via hipótese escondida, via cota
> que já é RH (por exemplo `D_N → 0`)?

Se SIM → circular → INDETERMINADO, mesmo que compile.
Se NÃO, e a cadeia passa no kernel com axiomas padrão + replay no consumidor original → baixa certificada.

## 6. Formato de entrega — protocolo final mantido

[1] Enunciado exato · [2] Arquivo .lean completo · [3] Axiomas (só padrão) · [4] Log no pino ·
[5] Tabela teorema | axiomas | hash | estado | C(y) ou bloqueio · [6] Conhecido vs. novo · [7] Bloqueio mínimo.

Autoauditoria: 1. axioma fora do padrão? 2. conclusão como premissa? (para Burnol: a prova de P usa RH,
direta ou indiretamente?) 3. lema sem prova nem import? 4. duplicata do main / banco v2/v3?
5. compila sem ciclo? Qualquer SIM nas 4 primeiras = INDETERMINADO.

Memória no repo + registro mestre. Primeiro relatório do dia começa pelos hashes do dia anterior + B5.
B5 BLOQUEADO_COM_MOTIVO — não reabrir. Sem backlog, sem recompilar o que já está no main.

## 7. Frase para o registro

Recíproca de Burnol transforma a transferência em equivalência provada P ⇔ RH no caso escalar, sem baixa.
O bloqueio mínimo para fechar RH pela rota escalar é exatamente 1: provar a cota inferior escalar sem usar
RH como premissa, direta ou indiretamente. Nos blocos de dimensão > 1 seguem 2 itens: T02 ligado a
`⟪y, S y⟫` do bloco de Gram e a cota por bloco sem RH.
