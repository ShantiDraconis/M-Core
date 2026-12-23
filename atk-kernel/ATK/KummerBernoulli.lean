import Mathlib.NumberTheory.Bernoulli
import ATK.FermatRegular
import ATK.SubelosBeal

/-!
# ATK — Critério de Kummer: o lado decidível para 23, 29, 31 e a irregularidade de 37

`IsRegularPrime p` (flt-regular) é `p ∤ h(ℚ(ζₚ))`. Calcular `h` para `p = 23, 29, 31` (grau 22–30) pela
cota de Minkowski não é viável no kernel (cota da ordem de `10⁷`). O critério de Kummer troca o
número de classes pelos números de Bernoulli:

  `p` regular ⟸ `p ∤ num(B_k)` para todo `k` par, `2 ≤ k ≤ p − 3`.

Aqui (incondicional, só axiomas padrão):

* `b'_n`: os números de Bernoulli `B'_n` da Mathlib para `n ≤ 32`, calculados no kernel pela
  recorrência `bernoulli'_def`;
* `ladoBernoulli_23`, `_29`, `_31`: **`p ∤ num(B_k)` para todo `k` par em `[2, p − 3]`** — a
  hipótese do critério de Kummer, verificada no kernel;
* `irregular_37`: **`37 ∣ num(B_32)`** — 37 é irregular (o primeiro), logo o elo regular não
  serve para `p = 37` e o que falta ali é FLT(37) (Wiles).

O que falta (classe 2, teorema publicado, `PROOF_REQUIRED`): `CriterioKummer p`, a implicação
"lado Bernoulli ⇒ regular" (Kummer 1850; via fórmula analítica do número de classes de `h⁻`). Com
ela, `bealFor_mdc_kummer` dá `BealFor` para `p ∣ mdc(x, y, z)`, `p ∈ {23, 29, 31}`.
-/

namespace ATK.KummerBernoulli

open Finset

theorem c_2_0 : Nat.choose 2 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_2_1 : Nat.choose 2 1 = 2 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_4_0 : Nat.choose 4 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_4_1 : Nat.choose 4 1 = 4 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_4_2 : Nat.choose 4 2 = 6 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_6_0 : Nat.choose 6 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_6_1 : Nat.choose 6 1 = 6 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_6_2 : Nat.choose 6 2 = 15 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_6_4 : Nat.choose 6 4 = 15 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_8_0 : Nat.choose 8 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_8_1 : Nat.choose 8 1 = 8 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_8_2 : Nat.choose 8 2 = 28 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_8_4 : Nat.choose 8 4 = 70 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_8_6 : Nat.choose 8 6 = 28 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_10_0 : Nat.choose 10 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_10_1 : Nat.choose 10 1 = 10 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_10_2 : Nat.choose 10 2 = 45 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_10_4 : Nat.choose 10 4 = 210 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_10_6 : Nat.choose 10 6 = 210 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_10_8 : Nat.choose 10 8 = 45 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_12_0 : Nat.choose 12 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_12_1 : Nat.choose 12 1 = 12 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_12_2 : Nat.choose 12 2 = 66 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_12_4 : Nat.choose 12 4 = 495 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_12_6 : Nat.choose 12 6 = 924 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_12_8 : Nat.choose 12 8 = 495 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_12_10 : Nat.choose 12 10 = 66 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_14_0 : Nat.choose 14 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_14_1 : Nat.choose 14 1 = 14 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_14_2 : Nat.choose 14 2 = 91 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_14_4 : Nat.choose 14 4 = 1001 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_14_6 : Nat.choose 14 6 = 3003 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_14_8 : Nat.choose 14 8 = 3003 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_14_10 : Nat.choose 14 10 = 1001 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_14_12 : Nat.choose 14 12 = 91 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_16_0 : Nat.choose 16 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_16_1 : Nat.choose 16 1 = 16 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_16_2 : Nat.choose 16 2 = 120 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_16_4 : Nat.choose 16 4 = 1820 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_16_6 : Nat.choose 16 6 = 8008 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_16_8 : Nat.choose 16 8 = 12870 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_16_10 : Nat.choose 16 10 = 8008 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_16_12 : Nat.choose 16 12 = 1820 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_16_14 : Nat.choose 16 14 = 120 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_18_0 : Nat.choose 18 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_18_1 : Nat.choose 18 1 = 18 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_18_2 : Nat.choose 18 2 = 153 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_18_4 : Nat.choose 18 4 = 3060 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_18_6 : Nat.choose 18 6 = 18564 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_18_8 : Nat.choose 18 8 = 43758 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_18_10 : Nat.choose 18 10 = 43758 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_18_12 : Nat.choose 18 12 = 18564 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_18_14 : Nat.choose 18 14 = 3060 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_18_16 : Nat.choose 18 16 = 153 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_0 : Nat.choose 20 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_1 : Nat.choose 20 1 = 20 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_2 : Nat.choose 20 2 = 190 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_4 : Nat.choose 20 4 = 4845 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_6 : Nat.choose 20 6 = 38760 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_8 : Nat.choose 20 8 = 125970 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_10 : Nat.choose 20 10 = 184756 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_12 : Nat.choose 20 12 = 125970 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_14 : Nat.choose 20 14 = 38760 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_16 : Nat.choose 20 16 = 4845 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_20_18 : Nat.choose 20 18 = 190 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_0 : Nat.choose 22 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_1 : Nat.choose 22 1 = 22 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_2 : Nat.choose 22 2 = 231 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_4 : Nat.choose 22 4 = 7315 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_6 : Nat.choose 22 6 = 74613 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_8 : Nat.choose 22 8 = 319770 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_10 : Nat.choose 22 10 = 646646 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_12 : Nat.choose 22 12 = 646646 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_14 : Nat.choose 22 14 = 319770 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_16 : Nat.choose 22 16 = 74613 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_18 : Nat.choose 22 18 = 7315 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_22_20 : Nat.choose 22 20 = 231 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_0 : Nat.choose 24 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_1 : Nat.choose 24 1 = 24 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_2 : Nat.choose 24 2 = 276 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_4 : Nat.choose 24 4 = 10626 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_6 : Nat.choose 24 6 = 134596 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_8 : Nat.choose 24 8 = 735471 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_10 : Nat.choose 24 10 = 1961256 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_12 : Nat.choose 24 12 = 2704156 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_14 : Nat.choose 24 14 = 1961256 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_16 : Nat.choose 24 16 = 735471 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_18 : Nat.choose 24 18 = 134596 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_20 : Nat.choose 24 20 = 10626 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_24_22 : Nat.choose 24 22 = 276 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_0 : Nat.choose 26 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_1 : Nat.choose 26 1 = 26 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_2 : Nat.choose 26 2 = 325 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_4 : Nat.choose 26 4 = 14950 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_6 : Nat.choose 26 6 = 230230 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_8 : Nat.choose 26 8 = 1562275 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_10 : Nat.choose 26 10 = 5311735 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_12 : Nat.choose 26 12 = 9657700 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_14 : Nat.choose 26 14 = 9657700 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_16 : Nat.choose 26 16 = 5311735 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_18 : Nat.choose 26 18 = 1562275 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_20 : Nat.choose 26 20 = 230230 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_22 : Nat.choose 26 22 = 14950 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_26_24 : Nat.choose 26 24 = 325 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_0 : Nat.choose 28 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_1 : Nat.choose 28 1 = 28 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_2 : Nat.choose 28 2 = 378 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_4 : Nat.choose 28 4 = 20475 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_6 : Nat.choose 28 6 = 376740 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_8 : Nat.choose 28 8 = 3108105 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_10 : Nat.choose 28 10 = 13123110 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_12 : Nat.choose 28 12 = 30421755 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_14 : Nat.choose 28 14 = 40116600 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_16 : Nat.choose 28 16 = 30421755 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_18 : Nat.choose 28 18 = 13123110 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_20 : Nat.choose 28 20 = 3108105 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_22 : Nat.choose 28 22 = 376740 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_24 : Nat.choose 28 24 = 20475 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_28_26 : Nat.choose 28 26 = 378 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_0 : Nat.choose 30 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_1 : Nat.choose 30 1 = 30 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_2 : Nat.choose 30 2 = 435 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_4 : Nat.choose 30 4 = 27405 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_6 : Nat.choose 30 6 = 593775 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_8 : Nat.choose 30 8 = 5852925 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_10 : Nat.choose 30 10 = 30045015 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_12 : Nat.choose 30 12 = 86493225 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_14 : Nat.choose 30 14 = 145422675 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_16 : Nat.choose 30 16 = 145422675 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_18 : Nat.choose 30 18 = 86493225 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_20 : Nat.choose 30 20 = 30045015 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_22 : Nat.choose 30 22 = 5852925 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_24 : Nat.choose 30 24 = 593775 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_26 : Nat.choose 30 26 = 27405 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_30_28 : Nat.choose 30 28 = 435 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_0 : Nat.choose 32 0 = 1 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_1 : Nat.choose 32 1 = 32 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_2 : Nat.choose 32 2 = 496 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_4 : Nat.choose 32 4 = 35960 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_6 : Nat.choose 32 6 = 906192 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_8 : Nat.choose 32 8 = 10518300 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_10 : Nat.choose 32 10 = 64512240 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_12 : Nat.choose 32 12 = 225792840 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_14 : Nat.choose 32 14 = 471435600 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_16 : Nat.choose 32 16 = 601080390 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_18 : Nat.choose 32 18 = 471435600 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_20 : Nat.choose 32 20 = 225792840 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_22 : Nat.choose 32 22 = 64512240 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_24 : Nat.choose 32 24 = 10518300 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_26 : Nat.choose 32 26 = 906192 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_28 : Nat.choose 32 28 = 35960 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem c_32_30 : Nat.choose 32 30 = 496 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; rfl

theorem b'_0 : bernoulli' 0 = 1 := bernoulli'_zero
theorem b'_1 : bernoulli' 1 = 1 / 2 := bernoulli'_one

theorem b'_3 : bernoulli' 3 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_9 : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_11 : bernoulli' 11 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_13 : bernoulli' 13 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_15 : bernoulli' 15 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_17 : bernoulli' 17 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_19 : bernoulli' 19 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_21 : bernoulli' 21 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_23 : bernoulli' 23 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_25 : bernoulli' 25 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_27 : bernoulli' 27 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_29 : bernoulli' 29 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_31 : bernoulli' 31 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem b'_2 : bernoulli' 2 = (1 : ℚ) / 6 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, c_2_0, c_2_1]
  norm_num

theorem b'_4 : bernoulli' 4 = (-1 : ℚ) / 30 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, c_4_0, c_4_1, c_4_2]
  norm_num

theorem b'_6 : bernoulli' 6 = (1 : ℚ) / 42 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, c_6_0, c_6_1, c_6_2, c_6_4]
  norm_num

theorem b'_8 : bernoulli' 8 = (-1 : ℚ) / 30 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, c_8_0, c_8_1, c_8_2, c_8_4, c_8_6]
  norm_num

theorem b'_10 : bernoulli' 10 = (5 : ℚ) / 66 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, c_10_0, c_10_1, c_10_2, c_10_4, c_10_6, c_10_8]
  norm_num

theorem b'_12 : bernoulli' 12 = (-691 : ℚ) / 2730 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, c_12_0, c_12_1, c_12_2, c_12_4, c_12_6, c_12_8, c_12_10]
  norm_num

theorem b'_14 : bernoulli' 14 = (7 : ℚ) / 6 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, b'_12, b'_13, c_14_0, c_14_1, c_14_2, c_14_4, c_14_6, c_14_8, c_14_10, c_14_12]
  norm_num

theorem b'_16 : bernoulli' 16 = (-3617 : ℚ) / 510 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, b'_12, b'_13, b'_14, b'_15, c_16_0, c_16_1, c_16_2, c_16_4, c_16_6, c_16_8, c_16_10, c_16_12, c_16_14]
  norm_num

theorem b'_18 : bernoulli' 18 = (43867 : ℚ) / 798 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, b'_12, b'_13, b'_14, b'_15, b'_16, b'_17, c_18_0, c_18_1, c_18_2, c_18_4, c_18_6, c_18_8, c_18_10, c_18_12, c_18_14, c_18_16]
  norm_num

theorem b'_20 : bernoulli' 20 = (-174611 : ℚ) / 330 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, b'_12, b'_13, b'_14, b'_15, b'_16, b'_17, b'_18, b'_19, c_20_0, c_20_1, c_20_2, c_20_4, c_20_6, c_20_8, c_20_10, c_20_12, c_20_14, c_20_16, c_20_18]
  norm_num

theorem b'_22 : bernoulli' 22 = (854513 : ℚ) / 138 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, b'_12, b'_13, b'_14, b'_15, b'_16, b'_17, b'_18, b'_19, b'_20, b'_21, c_22_0, c_22_1, c_22_2, c_22_4, c_22_6, c_22_8, c_22_10, c_22_12, c_22_14, c_22_16, c_22_18, c_22_20]
  norm_num

theorem b'_24 : bernoulli' 24 = (-236364091 : ℚ) / 2730 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, b'_12, b'_13, b'_14, b'_15, b'_16, b'_17, b'_18, b'_19, b'_20, b'_21, b'_22, b'_23, c_24_0, c_24_1, c_24_2, c_24_4, c_24_6, c_24_8, c_24_10, c_24_12, c_24_14, c_24_16, c_24_18, c_24_20, c_24_22]
  norm_num

theorem b'_26 : bernoulli' 26 = (8553103 : ℚ) / 6 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, b'_12, b'_13, b'_14, b'_15, b'_16, b'_17, b'_18, b'_19, b'_20, b'_21, b'_22, b'_23, b'_24, b'_25, c_26_0, c_26_1, c_26_2, c_26_4, c_26_6, c_26_8, c_26_10, c_26_12, c_26_14, c_26_16, c_26_18, c_26_20, c_26_22, c_26_24]
  norm_num

theorem b'_28 : bernoulli' 28 = (-23749461029 : ℚ) / 870 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, b'_12, b'_13, b'_14, b'_15, b'_16, b'_17, b'_18, b'_19, b'_20, b'_21, b'_22, b'_23, b'_24, b'_25, b'_26, b'_27, c_28_0, c_28_1, c_28_2, c_28_4, c_28_6, c_28_8, c_28_10, c_28_12, c_28_14, c_28_16, c_28_18, c_28_20, c_28_22, c_28_24, c_28_26]
  norm_num

theorem b'_30 : bernoulli' 30 = (8615841276005 : ℚ) / 14322 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, b'_12, b'_13, b'_14, b'_15, b'_16, b'_17, b'_18, b'_19, b'_20, b'_21, b'_22, b'_23, b'_24, b'_25, b'_26, b'_27, b'_28, b'_29, c_30_0, c_30_1, c_30_2, c_30_4, c_30_6, c_30_8, c_30_10, c_30_12, c_30_14, c_30_16, c_30_18, c_30_20, c_30_22, c_30_24, c_30_26, c_30_28]
  norm_num

theorem b'_32 : bernoulli' 32 = (-7709321041217 : ℚ) / 510 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, b'_0, b'_1, b'_2, b'_3, b'_4, b'_5, b'_6, b'_7, b'_8, b'_9, b'_10, b'_11, b'_12, b'_13, b'_14, b'_15, b'_16, b'_17, b'_18, b'_19, b'_20, b'_21, b'_22, b'_23, b'_24, b'_25, b'_26, b'_27, b'_28, b'_29, b'_30, b'_31, c_32_0, c_32_1, c_32_2, c_32_4, c_32_6, c_32_8, c_32_10, c_32_12, c_32_14, c_32_16, c_32_18, c_32_20, c_32_22, c_32_24, c_32_26, c_32_28, c_32_30]
  norm_num


/-- `p` não divide o numerador de `q` (forma sem `Rat.num`: `q = n/d` com `p ∤ n`, `p ∤ d`). -/
def NaoDivide (p : ℕ) (q : ℚ) : Prop := ∃ n d : ℤ, ¬ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ d ∧ q = n / d

/-- Lado Bernoulli do critério de Kummer para `p`. -/
def LadoBernoulli (p : ℕ) : Prop :=
  ∀ k, Even k → 2 ≤ k → k ≤ p - 3 → NaoDivide p (bernoulli k)

/-- **O elo exato que falta** (Kummer): lado Bernoulli ⇒ `p` regular. -/
def CriterioKummer (p : ℕ) : Prop := LadoBernoulli p → IsRegularPrime p

theorem bern_eq {k : ℕ} (hk : k ≠ 1) : bernoulli k = bernoulli' k :=
  bernoulli_eq_bernoulli'_of_ne_one hk

theorem ladoBernoulli_23 : LadoBernoulli 23 := by
  intro k hk h2 hp
  have hk' : k ≤ 20 := hp
  rw [bern_eq (by omega)]
  obtain ⟨m, rfl⟩ := hk
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ 10 := by omega
  interval_cases m
  · exact ⟨1, 6, by decide, by decide, by rw [show 1 + 1 = 2 from rfl, b'_2]; norm_num⟩
  · exact ⟨-1, 30, by decide, by decide, by rw [show 2 + 2 = 4 from rfl, b'_4]; norm_num⟩
  · exact ⟨1, 42, by decide, by decide, by rw [show 3 + 3 = 6 from rfl, b'_6]; norm_num⟩
  · exact ⟨-1, 30, by decide, by decide, by rw [show 4 + 4 = 8 from rfl, b'_8]; norm_num⟩
  · exact ⟨5, 66, by decide, by decide, by rw [show 5 + 5 = 10 from rfl, b'_10]; norm_num⟩
  · exact ⟨-691, 2730, by decide, by decide, by rw [show 6 + 6 = 12 from rfl, b'_12]; norm_num⟩
  · exact ⟨7, 6, by decide, by decide, by rw [show 7 + 7 = 14 from rfl, b'_14]; norm_num⟩
  · exact ⟨-3617, 510, by decide, by decide, by rw [show 8 + 8 = 16 from rfl, b'_16]; norm_num⟩
  · exact ⟨43867, 798, by decide, by decide, by rw [show 9 + 9 = 18 from rfl, b'_18]; norm_num⟩
  · exact ⟨-174611, 330, by decide, by decide, by rw [show 10 + 10 = 20 from rfl, b'_20]; norm_num⟩

theorem ladoBernoulli_29 : LadoBernoulli 29 := by
  intro k hk h2 hp
  have hk' : k ≤ 26 := hp
  rw [bern_eq (by omega)]
  obtain ⟨m, rfl⟩ := hk
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ 13 := by omega
  interval_cases m
  · exact ⟨1, 6, by decide, by decide, by rw [show 1 + 1 = 2 from rfl, b'_2]; norm_num⟩
  · exact ⟨-1, 30, by decide, by decide, by rw [show 2 + 2 = 4 from rfl, b'_4]; norm_num⟩
  · exact ⟨1, 42, by decide, by decide, by rw [show 3 + 3 = 6 from rfl, b'_6]; norm_num⟩
  · exact ⟨-1, 30, by decide, by decide, by rw [show 4 + 4 = 8 from rfl, b'_8]; norm_num⟩
  · exact ⟨5, 66, by decide, by decide, by rw [show 5 + 5 = 10 from rfl, b'_10]; norm_num⟩
  · exact ⟨-691, 2730, by decide, by decide, by rw [show 6 + 6 = 12 from rfl, b'_12]; norm_num⟩
  · exact ⟨7, 6, by decide, by decide, by rw [show 7 + 7 = 14 from rfl, b'_14]; norm_num⟩
  · exact ⟨-3617, 510, by decide, by decide, by rw [show 8 + 8 = 16 from rfl, b'_16]; norm_num⟩
  · exact ⟨43867, 798, by decide, by decide, by rw [show 9 + 9 = 18 from rfl, b'_18]; norm_num⟩
  · exact ⟨-174611, 330, by decide, by decide, by rw [show 10 + 10 = 20 from rfl, b'_20]; norm_num⟩
  · exact ⟨854513, 138, by decide, by decide, by rw [show 11 + 11 = 22 from rfl, b'_22]; norm_num⟩
  · exact ⟨-236364091, 2730, by decide, by decide, by rw [show 12 + 12 = 24 from rfl, b'_24]; norm_num⟩
  · exact ⟨8553103, 6, by decide, by decide, by rw [show 13 + 13 = 26 from rfl, b'_26]; norm_num⟩

theorem ladoBernoulli_31 : LadoBernoulli 31 := by
  intro k hk h2 hp
  have hk' : k ≤ 28 := hp
  rw [bern_eq (by omega)]
  obtain ⟨m, rfl⟩ := hk
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ 14 := by omega
  interval_cases m
  · exact ⟨1, 6, by decide, by decide, by rw [show 1 + 1 = 2 from rfl, b'_2]; norm_num⟩
  · exact ⟨-1, 30, by decide, by decide, by rw [show 2 + 2 = 4 from rfl, b'_4]; norm_num⟩
  · exact ⟨1, 42, by decide, by decide, by rw [show 3 + 3 = 6 from rfl, b'_6]; norm_num⟩
  · exact ⟨-1, 30, by decide, by decide, by rw [show 4 + 4 = 8 from rfl, b'_8]; norm_num⟩
  · exact ⟨5, 66, by decide, by decide, by rw [show 5 + 5 = 10 from rfl, b'_10]; norm_num⟩
  · exact ⟨-691, 2730, by decide, by decide, by rw [show 6 + 6 = 12 from rfl, b'_12]; norm_num⟩
  · exact ⟨7, 6, by decide, by decide, by rw [show 7 + 7 = 14 from rfl, b'_14]; norm_num⟩
  · exact ⟨-3617, 510, by decide, by decide, by rw [show 8 + 8 = 16 from rfl, b'_16]; norm_num⟩
  · exact ⟨43867, 798, by decide, by decide, by rw [show 9 + 9 = 18 from rfl, b'_18]; norm_num⟩
  · exact ⟨-174611, 330, by decide, by decide, by rw [show 10 + 10 = 20 from rfl, b'_20]; norm_num⟩
  · exact ⟨854513, 138, by decide, by decide, by rw [show 11 + 11 = 22 from rfl, b'_22]; norm_num⟩
  · exact ⟨-236364091, 2730, by decide, by decide, by rw [show 12 + 12 = 24 from rfl, b'_24]; norm_num⟩
  · exact ⟨8553103, 6, by decide, by decide, by rw [show 13 + 13 = 26 from rfl, b'_26]; norm_num⟩
  · exact ⟨-23749461029, 870, by decide, by decide, by rw [show 14 + 14 = 28 from rfl, b'_28]; norm_num⟩

/-- **37 é irregular**: `37 ∣ num(B₃₂)` (`B₃₂ = -7709321041217/510`). -/
theorem irregular_37 : ∃ n d : ℤ, (37 : ℤ) ∣ n ∧ ¬ (37 : ℤ) ∣ d ∧ bernoulli 32 = n / d :=
  ⟨-7709321041217, 510, by decide, by decide, by rw [bern_eq (by norm_num), b'_32]; norm_num⟩

/-- Com o critério de Kummer, `p ∈ {23, 29, 31}` é regular. -/
theorem regular_de_kummer {p : ℕ} (hp : p = 23 ∨ p = 29 ∨ p = 31) (hK : CriterioKummer p) :
    IsRegularPrime p := by
  rcases hp with rfl | rfl | rfl
  · exact hK ladoBernoulli_23
  · exact hK ladoBernoulli_29
  · exact hK ladoBernoulli_31

/-- **Elo de Beal para `p ∈ {23, 29, 31}`** condicionado só ao critério de Kummer (classe 2). -/
theorem bealFor_mdc_kummer {p x y z : ℕ} (hp : p = 23 ∨ p = 29 ∨ p = 31) (hK : CriterioKummer p)
    (h : p ∣ Nat.gcd x (Nat.gcd y z)) : ATK.BealPartial.BealFor x y z := by
  have hpp : p.Prime := by rcases hp with rfl | rfl | rfl <;> norm_num
  exact ATK.SubelosBeal.bealFor_mdc_regular hpp (by rcases hp with rfl | rfl | rfl <;> norm_num)
    (regular_de_kummer hp hK) h

end ATK.KummerBernoulli

#print axioms ATK.KummerBernoulli.ladoBernoulli_31
#print axioms ATK.KummerBernoulli.irregular_37
#print axioms ATK.KummerBernoulli.bealFor_mdc_kummer
