# Entrega 01/01 — Beal Q3 inteira reduzida a quatro pontes

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515). Hashes de 31/12: checkpoint M-private #321 (CHECKPOINT_MATRIZ_E_20270101.json 3b2b4587…). Registro mestre 340 / 2836, terminal 0. 0/11; 0/7.

## [1] Enunciado
`q3_de_pontes : DarmonMerelCube → PonteBEN → PonteQ44 → Ponte344 → Q F3`

F3 = dois expoentes 4 e o terceiro primo ≥ 3.
- (4,4,3): Darmon–Merel (hipótese já no kernel, `q3_443_de_dm`).
- (4,4,q), q ≥ 5: Bennett–Ellenberg–Ng (`PonteBEN`, #529).
- (4,q,4) e (q,4,4), q ≥ 5: `PonteQ44` = Teorema 2.9 (α = 0) do survey arXiv 2412.11933, atribuído a [54, 55] (uma delas de A. Dąbrowski, Bull. Austral. Math. Soc. 76 (2007)). A fonte primária do caso α = 0 não foi conferida: o artigo de Dąbrowski que li cobre α ≥ 1 e α = 0 só para p acima de uma constante efetiva. **NÃO_VERIFICADO.**
- (4,3,4) e (3,4,4): `Ponte344`, atribuída pelo survey (v2) a Cohen, Number Theory II, Prop. 14.6.6. Não conferida. **NÃO_VERIFICADO.**

## [2] Arquivo
`atk-kernel/ATK/BealQ3Completa20261231.lean` `d1af5fe99195ca3e0cf943b7c214c8272a9aa329639d0371d4cc9a848811adc3`

## [3] Axiomas
q3_de_pontes: [propext, Classical.choice, Quot.sound]; sem_q44: [propext, Quot.sound].

## [4] Compilação
ce.sh OK; leanchecker 0; ATKExtra rc 0; ciclos `0 []`.

## [5] Tabela
| Teorema | Axiomas | Estado | Bloqueio |
|---|---|---|---|
| q3_de_pontes | padrão | REDUÇÃO (Q3 ⇐ 4 pontes) | conferir as fontes primárias de PonteQ44 e Ponte344; as 4 pontes dependem de modularidade, fora do kernel |

## [6] Conhecido × novo
Novo no kernel: Q3 inteira sob pontes. Antes (#528–#530) restavam (4,4,3) sem ligação com DM no mesmo teorema, q ∈ {3,5,7} e q ≡ 3 mod 4 com base ímpar.
Fora do kernel: busca numérica, a⁴ + b⁴ = c³ sem solução coprima com a, b < 20 000 (não é baixa).

## [7] Bloqueio mínimo
Q3: as quatro pontes como teoremas no kernel (pedem modularidade / curvas de Frey). Para passar de NÃO_VERIFICADO a CONDICIONAL: ler as fontes primárias de PonteQ44 (α = 0) e Ponte344.

## Autoauditoria
1 Não. 2 Não (as pontes são hipóteses explícitas, nenhuma é Q3). 3 Não. 4 Não (q3_443_de_dm e q3_44q_de_ben são reusados, não repetidos). 5 Não.

## Adendo 01/01 19:30 — fonte de `Ponte344`
- O PDF da página de H. Cohen (math.u-bordeaux.fr, `numthrybook.pdf`) traz só o sumário dos dois volumes, não o texto.
- No sumário, 14.6.6 é "The Equation x⁴ − y⁶ = z²". A seção que trata x⁴ − y⁴ = z³ (assinatura (3,4,4)) e x⁴ + y⁴ = z³ é a **14.6.3, "The Equations x⁴ ± y⁴ = z³"**. A citação "Prop. 14.6.6" do survey parece trocada.
- O enunciado da 14.6.3 não foi lido (texto do livro não disponível de graça). `Ponte344` segue **NÃO_VERIFICADO**. Duas tentativas de fonte (survey, página do autor) sem o enunciado primário: rota trocada; reabre só com o texto do livro.
