import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Topology

namespace ShantiDraconis.WitnessBooks.YM

/-- Every cutoff has a positive gap in this example, but no positive
cutoff-independent lower bound exists. This is a scalar obstruction. -/
theorem positive_cutoff_gaps_not_uniform :
    ∃ gap : ℕ → ℝ, (∀ n, 0 < gap n) ∧
      ¬ ∃ m : ℝ, 0 < m ∧ ∀ n, m ≤ gap n := by
  refine ⟨fun n => 1 / ((n : ℝ) + 1), fun n => by positivity, ?_⟩
  rintro ⟨m, hm, hbound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / m)
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have htmp : 1 < (n : ℝ) * m := (div_lt_iff₀ hm).mp hn
  have hlt : 1 / ((n : ℝ) + 1) < m := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  exact (not_lt_of_ge (hbound n)) hlt

/-- Uniform temporal clustering passes to a scalar limit once both normalized
correlations and physical times converge. No Yang–Mills existence is assumed
as a conclusion of this lemma. -/
theorem uniform_clustering_survives_correlator_limit
    {corr variance physTime : ℕ → ℝ} {c v t m : ℝ}
    (hc : Tendsto corr atTop (𝓝 c))
    (hv : Tendsto variance atTop (𝓝 v))
    (ht : Tendsto physTime atTop (𝓝 t))
    (hbound : ∀ᶠ n in atTop, |corr n| ≤ variance n * Real.exp (-(m * physTime n))) :
    |c| ≤ v * Real.exp (-(m * t)) := by
  have hexp : Tendsto (fun n => Real.exp (-(m * physTime n))) atTop
      (𝓝 (Real.exp (-(m * t)))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds.mul ht).neg))
  exact le_of_tendsto_of_tendsto hc.abs (hv.mul hexp) hbound

#print axioms positive_cutoff_gaps_not_uniform
#print axioms uniform_clustering_survives_correlator_limit

end ShantiDraconis.WitnessBooks.YM
