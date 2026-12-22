import ATK.ResidualFrontierRH

/-!
# ATK — o menor 3×3 contíguo de `Ξ` em forma polinomial e a condensação `cD₃`

Separado de `ATK.ResidualFrontierRH` para que uma falha na avaliação da matriz (`fin_cases` e `simp`)
não derrube os corolários de RH. Com `(a, b, c, d, e) = (aₙ, …, aₙ₊₄)`:

* `menor3_matriz`: o menor de `ATK.ResidualFrontierRH.menor3` é `!![c, b, a; d, c, b; e, d, c]`;
* `menor3_poli`: `D₃ = c³ − 2bcd + b²e + ad² − ace` (via `ATK.XiTP.toeplitz_three_matrix_det`);
* `cD3_condensacao`: `c·D₃ = (c² − bd)² − (b² − ac)(d² − ce)` (via
  `ATK.XiTP.toeplitz_three_condensation`), a grandeza das janelas `n = 0…40` de
  `numerics/xi_condensation_n40.json`;
* `cD3_poli_de_rh`: **sob RH, essa grandeza é `≥ 0` para todo `n`**.
-/

namespace ATK.ResidualFrontierRH

open ATK.XiTP

theorem menor3_matriz (n : ℕ) :
    (Matrix.of fun p q : Fin 3 =>
      if colunas3 q ≤ linhas3 n p then aXi (linhas3 n p - colunas3 q) else 0) =
      !![aXi (n + 2), aXi (n + 1), aXi n;
        aXi (n + 3), aXi (n + 2), aXi (n + 1);
        aXi (n + 4), aXi (n + 3), aXi (n + 2)] := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [linhas3, colunas3] <;> (try split_ifs) <;>
    (try congr 1) <;> omega

theorem menor3_poli (n : ℕ) :
    menor3 n = aXi (n + 2) ^ 3 - 2 * aXi (n + 1) * aXi (n + 2) * aXi (n + 3)
      + aXi (n + 1) ^ 2 * aXi (n + 4) + aXi n * aXi (n + 3) ^ 2
      - aXi n * aXi (n + 2) * aXi (n + 4) := by
  unfold menor3
  rw [menor3_matriz, toeplitz_three_matrix_det]

theorem cD3_condensacao (n : ℕ) :
    aXi (n + 2) * menor3 n =
      (aXi (n + 2) ^ 2 - aXi (n + 1) * aXi (n + 3)) ^ 2
        - (aXi (n + 1) ^ 2 - aXi n * aXi (n + 2)) * (aXi (n + 3) ^ 2 - aXi (n + 2) * aXi (n + 4)) := by
  unfold menor3
  rw [menor3_matriz, toeplitz_three_condensation]

/-- **Sob RH, `cD₃ = (c² − bd)² − (b² − ac)(d² − ce) ≥ 0` em toda janela `n`.** -/
theorem cD3_poli_de_rh (h : RiemannHypothesis) (n : ℕ) :
    0 ≤ (aXi (n + 2) ^ 2 - aXi (n + 1) * aXi (n + 3)) ^ 2
      - (aXi (n + 1) ^ 2 - aXi n * aXi (n + 2)) * (aXi (n + 3) ^ 2 - aXi (n + 2) * aXi (n + 4)) := by
  rw [← cD3_condensacao]
  exact cD3_de_rh h n

end ATK.ResidualFrontierRH

#print axioms ATK.ResidualFrontierRH.menor3_matriz
#print axioms ATK.ResidualFrontierRH.menor3_poli
#print axioms ATK.ResidualFrontierRH.cD3_condensacao
#print axioms ATK.ResidualFrontierRH.cD3_poli_de_rh
