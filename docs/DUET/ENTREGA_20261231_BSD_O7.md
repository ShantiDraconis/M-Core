# Entrega 31/12 — BSD O7/Ш: esqueleto Lean (só o que falta)

Prompt usado (cronograma do usuário, 31/12 20:21): "BSD O7/Ш esqueleto Lean, só o que faltar, sem
árvore inteira." Antecipado porque o B5 fiel ficou bloqueado (regra do cronograma: corta e passa).

## [1] Enunciados
- `sha_finite_iff_selmer_growth`: `Finite Ш(E) ↔ ∃ M, ∀ k, #Sel_{n_k}(E) ≤ M · n_k^r · #E(ℚ)[n_k]`.
- `card_sha_eq_zero_iff`: `Nat.card Ш(E) = 0 ↔ Infinite Ш(E)`. `#Ш = 0` aqui é a convenção de `Nat.card` para tipos infinitos, não uma afirmação aritmética (não diz que Ш infinito é vazio).
- `formulaRefinada_iff`: `FormulaRefinada E ↔ SelmerGrowthBounded E ∧ LeadingCoefficientIdentity E`.
- `O7_iff`: `RefinedOpen modeloCompleto ↔ ∀ E, SelmerGrowthBounded E ∧ LeadingCoefficientIdentity E`.

## [2] Arquivo
`atk-kernel/ATK/BSDO7Esqueleto20261231.lean`, SHA-256
`90f10093e5dbd94e04f99967c8ce952da1311c3f6cf5e7f7b352d391f609317d`.

## [3] Axiomas
propext, Classical.choice, Quot.sound (os quatro teoremas).

## [4] Log
`lean ATK/BSDO7Esqueleto20261231.lean`: 0 erros, 4,1 s; `leanchecker ATK.BSDO7Esqueleto20261231`:
saída 0. `ATKExtra` compila; ciclos 0.

## [5] Tabela
| Teorema | Axiomas | Hash (arquivo, 16) | Estado | C(y) ou bloqueio |
|---|---|---|---|---|
| sha_finite_iff_selmer_growth | padrão | 90f10093e5dbd94e | compilado | completo (equivalência) |
| card_sha_eq_zero_iff | padrão | 90f10093e5dbd94e | compilado | completo |
| formulaRefinada_iff | padrão | 90f10093e5dbd94e | compilado | completo (equivalência) |
| O7_iff | padrão | 90f10093e5dbd94e | compilado | O7 aberto: falta SelmerGrowthBounded e LeadingCoefficientIdentity para toda E |

## [6] Conhecido vs novo
Conhecido: Selmer finito e fatoração (#504, #511), `sha_uniform_B_residual`, a fórmula refinada em si.
Novo: critério de finitude de Ш só em Selmer, torção e posto; zero tipado de #Ш; decomposição exata de O7.

## [7] Bloqueio mínimo
`SelmerGrowthBounded E` para toda E é equivalente a Ш finito (aberto em geral; conhecido em posto
analítico ≤ 1 por Kolyvagin, fora do kernel). `LeadingCoefficientIdentity E` exige a continuação de
L(E,s) e o valor do coeficiente líder (aberto). Equivalências, não baixas.

## Auto-auditoria
axioma fora do padrão: não · conclusão como premissa: não (equivalências declaradas como tal) ·
lema não provado ou não importado: não · duplicata de GramSchur ou de hash existente: não ·
compila sem ciclo: sim. Estado: esqueleto compilado; O7 INDETERMINADO.
