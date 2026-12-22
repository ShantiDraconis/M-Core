import ATK.Conditional.RiemannLogDerivative
import ATK.BaezDuarteBridge

/-!
# Varredura das hipóteses do main (22/12)

91 proposições fechadas aparecem como hipótese explícita de teoremas em `ATK`/`ATKExtra`
(`scripts/HypothesisSweep.lean`); nenhum `axiom` nos namespaces do projeto. A tabela completa
(hipótese → classe → resultado) está em `registro/HIPOTESES_VARREDURA_20261222.json` e em
`docs/convergencia-unificada/VARREDURA_HIPOTESES.md`.

Descarregadas aqui:

* **(a) provada**: `BaezDuarteCriterion` já é teorema (`ATK.BaezDuarteBridge.baezDuarteCriterion`);
  os 7 teoremas que a recebem como hipótese ficam incondicionais nesse ponto (`bd_descarregado`).
* **(b) refutada**: `LogDerivPositivity` (`Re(ζ'/ζ) > 0` em `Re s > 1/2` fora dos zeros) é falsa:
  em `s = 2`, `ζ'/ζ(2) = −Σ Λ(n)/n² < 0` (`nao_logDerivPositivity`). A rota condicional
  `logDerivPositivity_implies_RH` é vácua.
-/

open ArithmeticFunction LSeries.notation Complex

namespace ATK.VarreduraHipoteses

/-- **(a)** O critério de Báez-Duarte é teorema do kernel. -/
theorem bd_descarregado : ATK.Conditional.Riemann.BaezDuarteCriterion :=
  ATK.BaezDuarteBridge.baezDuarteCriterion

/-- `Re(ζ'(2)/ζ(2)) < 0`. -/
theorem re_logDeriv_dois_neg : (deriv riemannZeta 2 / riemannZeta 2).re < 0 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hL := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hsum := LSeriesSummable_vonMangoldt hs
  have hterm : ∀ n : ℕ, (LSeries.term (fun n => (Λ n : ℂ)) 2 n).re =
      if n = 0 then 0 else Λ n / (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, if_neg hn]
      have : ((n : ℂ) ^ (2 : ℂ)) = ((n : ℝ) ^ 2 : ℝ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]; push_cast; ring
      rw [this, ← ofReal_div, ofReal_re]
  have hre : (LSeries (fun n => (Λ n : ℂ)) 2).re =
      ∑' n : ℕ, (LSeries.term (fun n => (Λ n : ℂ)) 2 n).re := Complex.re_tsum hsum
  have hsumre : Summable fun n : ℕ => (LSeries.term (fun n => (Λ n : ℂ)) 2 n).re :=
    Complex.reCLM.summable hsum
  have hpos : 0 < ∑' n : ℕ, (LSeries.term (fun n => (Λ n : ℂ)) 2 n).re := by
    refine hsumre.tsum_pos (fun n => ?_) 2 ?_
    · rw [hterm]; split_ifs
      · exact le_rfl
      · exact div_nonneg vonMangoldt_nonneg (by positivity)
    · rw [hterm, if_neg (by norm_num), vonMangoldt_apply_prime Nat.prime_two]
      have := Real.log_pos (by norm_num : (1:ℝ) < 2)
      push_cast; positivity
  have : (deriv riemannZeta 2 / riemannZeta 2).re = -(LSeries (fun n => (Λ n : ℂ)) 2).re := by
    rw [hL, neg_div, neg_re, neg_neg]
  rw [this, hre]; linarith

/-- **(b)** `LogDerivPositivity` é falsa. -/
theorem nao_logDerivPositivity : ¬ ATK.Conditional.RiemannLogDerivative.LogDerivPositivity := by
  intro h
  have h2 := h 2 (by norm_num) (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  linarith [re_logDeriv_dois_neg]

end ATK.VarreduraHipoteses

#print axioms ATK.VarreduraHipoteses.bd_descarregado
#print axioms ATK.VarreduraHipoteses.re_logDeriv_dois_neg
#print axioms ATK.VarreduraHipoteses.nao_logDerivPositivity
