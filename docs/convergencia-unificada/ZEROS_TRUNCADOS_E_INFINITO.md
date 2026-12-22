# Zeros de truncações, ¬RH como hipótese, zero e infinito (22/12)

Todos os teoremas abaixo passam no gate: só `propext`, `Classical.choice`, `Quot.sound`.

## Certificados pedidos

| Item | Enunciado | Estado | Onde |
|---|---|---|---|
| (A) | `s−1 → 0`, `‖ζ(s)‖ → ∞` e `(s−1)ζ(s) → 1` em `s → 1` | CLOSED_MATH (kernel) | `ATK.CertificadosZeta.zero_vezes_infinito` |
| (B) | único zero da faixa com `0 < Im ≤ 14,5`; na linha; simples; `14,13 < Im < 14,14` | VERIFICATION_REQUIRED no kernel; certificado Arb | `ATK.CertificadosZeta.PrimeiroZero`; `registro/certificados_arb/zeta_ABC_20261222.json` |
| (C) | um único zero simples `z` de `P₅₀` em `‖z − c‖ < 10⁻⁶`, `c ≈ 0,75168414 + 14,05138085 i`; `‖ζ‖ ≥ 0,189` no disco | Arb (Rouché + bola de ζ); parte de kernel: `cauda_C` (`T₅₀(z) = ζ(z)`, `‖T₅₀(z)‖ ≥ m`, `Re z ≠ ½`) | `ATK.CertificadosZeta.cauda_C`, `cC_longe_da_linha` |

Lacuna exata de (B) e da parte numérica de (C): o kernel não avalia `n^{−s}` com expoente complexo
não racional de forma certificada (exp, cos, sin), nem tem a contagem de Turing `N(T)`. O
certificado é Arb (python-flint 0.9.0, 200 bits), arquivo com sha256
`ba6b325eb31532fe13801b7ed16dd4058e0ec3ce7933adf2c9fae2830b0b74b1`.

(B) por Arb: `N(14,5) = 1` (com multiplicidade), `Z(14,13) ∈ −0,003746… ± 1e−58`,
`Z(14,14) ∈ +0,004185… ± 1e−58`, `|Im Z| ≤ 1e−58` nos dois pontos.
(C) por Arb: `|P(c)| ≈ 4,6e−39`, `|P′(c)| ≈ 1,359`, `sup|P″|` no quadrado de lado `2·10⁻⁶` `≤ 3,361`;
Rouché: `|P(c)| + sup|P″|·r²/2 < r·|P′(c)|`. `ζ` no quadrado `∈ [0,1870 ± 7e−5] + [−0,0281 ± 5e−5] i`.

## Truncações e cauda (kernel)

* `ATK.ZerosTruncados.zeta_ne_zero_re_nonpos`: `Re s ≤ 0`, `s ≠ 0`, não trivial ⇒ `ζ(s) ≠ 0`.
* `cauda_zeroP2`: os zeros de `P₂ = 1 + 2^{−s}` são `(2k+1)πi/log 2`, todos com `Re = 0`; lá `ζ ≠ 0`
  e a cauda é `ζ` inteira. É o que se vê "no eixo imaginário" ao truncar.
* `zero_truncado_re_ge_one`, `zero_truncado_re_nonpos`: zeros de `P_N` fora da faixa nunca são zeros de `ζ`.
* `naoRH_iff : ¬RH ↔ ZeroForaDaLinha` (zero com `0 < Re < 1`, `Re ≠ ½`).

## ¬RH como hipótese explícita (kernel, `ATK.QuebraNaoRH`)

`quebra`: cada `RH ↔ X` do ATK vira `ZeroForaDaLinha → ¬X`. Instâncias: `DN` de Báez-Duarte, Jensen,
critério η, energia do hexagrama, colares, sistema `(k,d,y)`, dispersão.
`cota_no_zero_truncado`: num zero de `ζ_N`, `‖ζ‖ ≤ ‖s‖·N^{−σ}/σ` (o indício é `|ζ|` pequeno, não `ζ = 0`).
`indicio_vira_zero` (Hurwitz): zeros de `ζ_N` que convergem para fora da linha, dentro da faixa,
refutam RH. `rh_limite_na_linha`: com RH, todo limite desses fica na linha.

## Zero e infinito (kernel, `ATK.EsferaInversao`)

* `homeoInv`: a inversão `0 ↔ ∞`, `z ↦ 1/z` é homeomorfismo involutivo de `OnePoint ℂ`.
* `w(s) = s/(1−s)`: `w(1−s) = 1/w(s)` — a equação funcional é a inversão que troca `0` e `∞`
  (o polo `s = 1` vai a `∞`, `s = 0` a `0`).
* `norm_w_eq_one_iff`: `‖w‖ = 1 ↔ Re s = ½`. `rh_iff_circulo`: RH ⟺ zeros da faixa no círculo unitário.
* `naoRH_iff_disco`: ¬RH ⟺ há zero da faixa no disco aberto `‖w‖ < 1` (o par simétrico fica fora).

## Hurwitz numérico (`numerics/hurwitz_zeros_truncados_*.json`)

| Truncação | N=10 | N=100 | N=1000 | artefatos (N ≥ 10) |
|---|---|---|---|---|
| Euler–Maclaurin corrigido (B₂, B₄) | `max|σ−½| = 2,5e−2` | `4,1e−8` | `2,1e−13` | nenhum |
| `ζ_N` do kernel | — | `4,4e−2` | `1,7e−2` | 3–4 perto de `σ → 0`, `t < 4`, `|ζ| ≈ 0,4` (saem da faixa) |

Nenhum zero de truncação fica parado fora da linha dentro da faixa quando `N` cresce: os que
estão perto de zeros de `ζ` migram para a linha; os outros saem pela borda `σ → 0`. Estado:
CONVERGING (observado), não fecha nada.

FINAL_ROOT_CLASSICAL: 0/7.

## L'Hôpital por ordens (`ATK.ZeroInfinito`, kernel)

Cada quantidade guarda ordem `m ∈ ℤ` e coeficiente líder `u(z₀) ≠ 0`: `f = (z − z₀)^m · u` perto de `z₀`.

* `rep_mul`: `ord(f·g) = ord f + ord g`; `rep_inv`: `ord(1/f) = −ord f` (zero ↔ infinito).
* `lhopital_ordem`: ordem total `0` ⇒ `f·g → u(z₀)·v(z₀)`; `lhopital_ordem_pos`: ordem total `> 0` ⇒ `→ 0`;
  `lhopital_quociente`: `0/0` ou `∞/∞` com ordens iguais ⇒ `f/g → u(z₀)/v(z₀)`.
* `germe_zeta_um`: `ζ` em `1` tem ordem `−1` e coeficiente `1`; `zero_vezes_infinito_por_ordem`
  recupera `(s−1)ζ(s) → 1` pela regra.
* `ordem_zeta_finita`: em `ρ ≠ 1`, a ordem de `ζ` é finita (princípio da identidade).
* `ordem_pos_de_zero`: num zero, ordem `≥ 1`. `residuo_log_deriv`: `(s − ρ)ζ'(s)/ζ(s) → ord_ρ ζ`.
* `ordem_C`: no zero certificado de `P₅₀` (item C), `ord ζ = 0` e `T₅₀ = ζ`; ordem `1` do truncamento,
  ordem `0` da função.

Um zero fora da linha, nesta linguagem, é um ponto `ρ` com `Re ρ ≠ ½` e `ord_ρ ζ ≥ 1`
(resíduo de `ζ'/ζ` positivo). Nenhum foi encontrado; estado OPEN_MATH para RH.
