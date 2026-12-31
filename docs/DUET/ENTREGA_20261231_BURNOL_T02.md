# Entrega 31/12 — Burnol / T02: lemas de transferência

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515, M-private #298). Não reaberto.
Hashes do dia: #511 BSDSelmerRankBound 92f26406…; #512 YMRazoes 2e9c508c…, AttackTheorems 3af141bc…;
#513 RHJanelasDefeito 1a4f5aeb…; #514 BSDO7Esqueleto 90f10093… (agora 129fd72f…, só docstring Nat.card);
#515 bloqueio_hodge_b5.md 6bfdf9aa….

Prompt usado: mensagem do usuário de 31/12 20:27 ("Motor — Próximo: Burnol / T02, lemas de transferência…").

## [1] Enunciado exato

`rh_of_T02_block_lower (K) (hK : ∀ j, 1 ≤ K j) (rr Λ a : ℕ → ℝ) (hΛ : ∀ j, 0 < Λ j)
 (hT02 : ∀ j, rr j / Λ j ≤ blockEnergy K j) (hlow : ∀ j, a j * Λ j * DN (K j) ≤ rr j)
 (hdiv : Σ_{j<J} a j → ∞) : RiemannHypothesis`

com `blockEnergy K j = Σ_{k∈[1,K(j+1))} u_k²/s_k − Σ_{k∈[1,K j)} u_k²/s_k` (energia de Schur do bloco).
Leitura: `rr j` = ‖r_j‖², `Λ j` = λ_max do bloco; `hT02` é T02 (ganho de Schur ≥ ‖r‖²/Λ) e `hlow` é a cota
inferior relativa de ‖r_j‖². TRANSFERÊNCIA: se a cota inferior vale, então RH.

`blockEnergy_single j : blockEnergy (· + 1) j = u_{j+1}²/s_{j+1}` e
`rh_of_scalar_lower`: no bloco escalar T02 é exato (Λ = s, ‖r‖² = u²) e a transferência só pede
`a_j · s_{j+1} · D_{j+1} ≤ u_{j+1}²` com `Σ a_j = ∞`.

## [2] Arquivo e hash

`atk-kernel/ATK/SGD/BurnolTransferencia20261231.lean`
SHA-256 5f91737c10ae988e99afae70c64c6591ba3cd0f226687f33d549efae45305190.
Também: `ATK/BSDO7Esqueleto20261231.lean` (docstring de `card_sha_eq_zero_iff`: `#Ш = 0` é convenção de
`Nat.card`, não aritmética), SHA-256 129fd72fd9697f0bb4718aa42caef4f35cc872be52539c6818ac1306e8724c38;
`docs/DUET/bsd_o7_sha_leitura_natcard.md` (texto da frente ChatGPT com 2 correções).

## [3] Axiomas

    'ATK.SGD.BurnolTransferencia.rh_of_T02_block_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ATK.SGD.BurnolTransferencia.blockEnergy_single' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ATK.SGD.BurnolTransferencia.rh_of_scalar_lower' depends on axioms: [propext, Classical.choice, Quot.sound]

## [4] Log de compilação (pino Lean 4.35.0 / Mathlib 56a00585)

    OK ATK/SGD/BurnolTransferencia20261231   (primeira tentativa)
    OK ATK/BSDO7Esqueleto20261231
    leanchecker ATK.SGD.BurnolTransferencia20261231  rc 0
    leanchecker ATK.BSDO7Esqueleto20261231           rc 0
    ATKExtra.lean (com o import novo)                 sem erro
    varredura de ciclos atk-kernel                    0 []

## [5] Tabela

| teorema | axiomas | hash do arquivo | estado | C(y) ou bloqueio |
| --- | --- | --- | --- | --- |
| rh_of_T02_block_lower | padrão | 5f91737c… | TRANSFERÊNCIA / INDETERMINADO | bloqueio: cota inferior `hlow` sem RH |
| blockEnergy_single | padrão | 5f91737c… | DEMONSTRADO (lema auxiliar) | — |
| rh_of_scalar_lower | padrão | 5f91737c… | TRANSFERÊNCIA / INDETERMINADO | idem, caso escalar |
| λ_max(S) ≤ λ_max(C) (`schur_complement_le`) | padrão | 3af141bc… (#512) | já no main, não refeito | — |

## [6] Conhecido vs. novo

Conhecido (no main, só referenciado): `GramSchur.rh_de_minorante_blocos`, `GramSchur.rh_of_block_energy`,
`GramSchur.rh_of_schur_unbounded`, `GramSchur.perda_relativa` (GramSchur.lean, SHA-256 6c3ef1c9…,
último commit 9add1f7dd); `SGD.AttackTheorems.schur_gain_lower` (T02) e `schur_complement_le` (#512).
A direção "cota inferior ⇒ RH" já existia em `rh_of_block_energy`.

Novo: a composição explícita com T02 em termos de ‖r_j‖² e λ_max do bloco (`rh_of_T02_block_lower`), o
cálculo da energia do bloco escalar e a forma escalar da transferência.

## [7] Bloqueio mínimo (INDETERMINADO)

1. `hlow` (cota inferior relativa de ‖r_j‖²) é pelo menos tão forte quanto RH. No caso escalar ela é
   equivalente a RH: com `a_j = 1 − D_{j+2}/D_{j+1}` (= u²/(s·D) por `perda_relativa`) `hlow` vale com
   igualdade, e `Σ a_j = ∞` equivale a `D_N → 0`, isto é, a RH. Esse argumento da recíproca está aqui no
   texto, não no kernel.
2. `hT02` é hipótese: a identificação de `blockEnergy` com `⟪y, S y⟫` do complemento de Schur do bloco de
   Gram não está formalizada.
3. Resposta à pergunta do Burnol: não foi encontrada cota inferior de ‖r‖² independente de RH. Desbloqueio
   exige uma cota inferior de ‖r_j‖² (ou de `u²/(s·D)` por blocos com soma divergente) provada sem usar
   `D_N → 0`.

## Autoauditoria

1. Axioma fora do padrão? Não.
2. Conclusão como premissa? Não literalmente; mas `hlow` é equivalente a RH no caso escalar → por isso
   TRANSFERÊNCIA / INDETERMINADO, não DEMONSTRADO.
3. Lema sem prova nem import? Não.
4. Duplicata do main / banco v2/v3? Parcial: é composição de `rh_of_block_energy` com T02; o conteúdo novo
   é só a composição e o caso escalar.
5. Compila sem ciclo? Sim (0 ciclos).

Registro mestre: 398 intactas, 0/11, 0/7, 0 baixas.
