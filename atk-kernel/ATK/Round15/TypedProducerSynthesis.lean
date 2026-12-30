import ATK.Round15.HardySignNegative
import ATK.Round15.PemPpolyDischarge
import Lean.Elab.Tactic.SolveByElim

/-! Bounded synthesis using a closed allowlist of typed producers. The tactic only returns a
kernel-checked proof term. It never modifies the registry, assumes missing facts, or inserts
a proof placeholder. Failure leaves the obligation open. -/
macro "mcore_synthesize" ps:Lean.Parser.Tactic.SolveByElim.args : tactic =>
  `(tactic| solve_by_elim (maxDepth := 8) only $ps)

namespace ATK.Round15.Synthesis

/-- Cross-module propagation; the engine selects and applies the exact premises. -/
theorem hardy_synthesized : ATK.AtaqueRH.Hardy := by
  mcore_synthesize [ATK.AtaqueRH.hardy_of_trocas, ATK.Round15.row804_exact]

theorem zero_synthesized : ATK.AtaqueRH.zerosReta.Nonempty := by
  mcore_synthesize [ATK.AtaqueRH.zero_de_sinalNegativo, ATK.Round15.row805_exact]

theorem pnp_conditional_synthesized (h : ATK.AtaquePvsNP.NPnaoEmPpoly) : ATK.LigacaoPNP.PneNPQ := by
  mcore_synthesize [ATK.AtaquePvsNP.p_ne_np_de_ppoly, ATK.Round15.row1092_exact, h]

/-- A missing premise cannot be supplied by a cyclic or unsupported route. -/
theorem missing_premise_test (A B : Prop) (h : A → B) : True := by
  fail_if_success
    have : B := by mcore_synthesize [h]
    trivial
  trivial

/-- Synthetic test of the refutation channel; not an entry in the mathematical worklist. -/
theorem refutation_synthesized : ¬ (0 : ℕ) = 1 := by
  mcore_synthesize [Nat.zero_ne_one]

#print axioms hardy_synthesized
#print axioms zero_synthesized
#print axioms pnp_conditional_synthesized
#print axioms missing_premise_test
#print axioms refutation_synthesized
end ATK.Round15.Synthesis
