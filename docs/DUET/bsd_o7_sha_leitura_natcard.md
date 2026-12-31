# BSD O7 / Ш — Leitura de Nat.card

Origem: texto da frente ChatGPT, colado pelo usuário em 31/12 20:28. Entra com duas correções do motor,
marcadas **[CORREÇÃO]** abaixo. Nada aqui é baixa.

Checkpoint: 20e88f82a169752b8e75b2517c9da2352e69fc40 | Rodada 536
Registro: 398 pendências, 0/11 testemunhas, 0/7 clássico, 0 baixas
Banco v2: SHA 3da3cc9b1f9116cb755be6acd2ce06fbb995b327982133ffa5261d86c66056c8 — 1.473 registros, 14 colunas, intacto
Banco v3: SHA 46d29166cedf6a599e18492367068ddb10f6ad6ff48fc21e194bb778c0503352 — v2 + linha VETO-B5, 1.474 registros
BSD O7 / Ш: PR #514 — esqueleto no main, INDETERMINADO
Hodge B5: PR #515 + M-private #298 — BLOQUEADO_COM_MOTIVO, não reabrir
Próximo: Burnol / T02 — lemas de transferência

## 1. Aviso de leitura — leia isto antes de qualquer conta com #Ш

`#Ш = 0 ⇔ Ш infinito` é convenção de `Nat.card` no Lean, não afirmação aritmética.

Em Lean, `Nat.card α` retorna um número natural. Por definição da codificação:

- se `α` é finito, `Nat.card α` = número de elementos de `α`;
- se `α` é infinito, `Nat.card α = 0` por convenção.

Isso NÃO significa que um conjunto infinito tem 0 elementos, nem que Ш infinito é vazio.
O `0` é um código, não uma contagem.

**[CORREÇÃO a]** O texto original dizia que `#Ш = 0` é ambíguo entre "Ш vazio" e "Ш infinito" e
construía um veto sobre essa ambiguidade. Isso está errado: Ш é um grupo, contém o neutro, nunca é vazio,
então `Nat.card Ш = 0 ⇔ Ш infinito` vale exatamente. É o que `card_sha_eq_zero_iff` prova no kernel
(ATK/BSDO7Esqueleto20261231.lean). A "Leitura 1 (Ш vazio)" e o veto baseado nela foram retirados.

Leitura correta: `#Ш = 0` no kernel quer dizer "Ш infinito", e só isso. Usar esse 0 como número
(somar, multiplicar, comparar com `#Sel_n` como se Ш tivesse 0 elementos) é erro de leitura.

Regra de veto (mantida, na forma corrigida): qualquer entrega que trate `#Ш = 0` como contagem
aritmética, por exemplo concluir `Ш = ∅` ou usar `#Ш = 0` numa fórmula BSD como fator nulo, é descartada
e marcada INDETERMINADO.

Veto explícito (versão do usuário, 31/12 20:34): ler `#Ш = 0` como "Ш tem 0 elementos" é proibido.

## 2. Equivalência central — PR #514

Ш é finito exatamente quando o crescimento de Selmer é limitado em toda escala `n_k`:

    Ш finito  ⇔  ∃ M, ∀ k, #Sel_{n_k} ≤ M · n_k^r · #E(Q)[n_k]

Onde:

- `Sel_n` = grupo de Selmer na escala n;
- **[CORREÇÃO b]** `r` = posto de `E(Q)` (fixo, dado pela curva), não uma constante livre;
  só `M` é existencial (existência a demonstrar, não assumida);
- `#E(Q)[n]` = número de pontos de n-torção de `E(Q)`;
- `n_k` = escala; a equivalência exige TODAS as escalas, não uma escala.

A equivalência é demonstrada como equivalência (`sha_finite_iff_selmer_growth`). Não é prova de finitude.
Marcar DEMONSTRADO aqui seria contar equivalência como prova — o mesmo erro da v1.

## 3. O7 dividido em duas partes — ambas INDETERMINADO

### Parte 1 — Crescimento limitado de Selmer
Enunciado: `∃ M, ∀ k, #Sel_{n_k} ≤ M · n_k^r · #E(Q)[n_k]`.
Estado: INDETERMINADO. Motivo: equivale à finitude de Ш, que está aberta.
Bloqueio mínimo: demonstrar a cota em toda escala sem assumir finitude de Ш. Se a prova usar finitude de Ш
como premissa, é circular — marcar TRANSFERÊNCIA, não PROVA.

### Parte 2 — Identidade do coeficiente líder
Enunciado: coeficiente líder de `L(E,s)` = fórmula BSD.
Estado: INDETERMINADO. Motivo: precisa da continuação analítica de `L(E,s)`.
Bloqueio mínimo: continuação de `L(E,s)` + identidade do coeficiente, sem assumir BSD como premissa.

O7 só fecha quando as duas partes fecharem com C(y) completo + hash distinto + autoauditoria sem "sim"
nas 4 primeiras perguntas.

## 4. Checklist de leitura para o próximo motor

1. Você leu `#Ш = 0` como "Ш infinito" (convenção de `Nat.card`) e não como contagem?
2. Você tem prova separada de finitude de Ш, ou está usando a equivalência de Selmer como se fosse essa prova?
3. Você está usando a equivalência de Selmer como prova de finitude? Se sim, pare — é equivalência.
4. A cota foi provada em TODA escala `n_k`, ou só em uma?
5. A identidade do coeficiente líder assume a continuação de `L(E,s)` como provada, ou como hipótese?

Se qualquer resposta for a versão errada, marque INDETERMINADO + bloqueio mínimo. Não marque DEMONSTRADO.

## 5. Formato de entrega — protocolo final mantido

[1] Enunciado exato · [2] Arquivo .lean completo · [3] Axiomas (só padrão) · [4] Log no pino ·
[5] Tabela teorema | axiomas | hash | estado | C(y) ou bloqueio · [6] Conhecido vs. novo · [7] Bloqueio mínimo.

Autoauditoria: 1. axioma fora do padrão? 2. conclusão como premissa? 3. lema sem prova nem import?
4. duplicata do main / banco v2/v3? 5. compila sem ciclo? Qualquer SIM nas 4 primeiras = INDETERMINADO.

Memória no repo + registro mestre. B5 BLOQUEADO_COM_MOTIVO — não reabrir. Sem backlog, sem recompilar.
