import ATK.VarreduraHipoteses

namespace ATK.Row1103ExactReplay
open ATK.Conditional.RiemannLogDerivative

/-- Exact historical consumer and refutation of its sole hypothesis.
No theorem of RiemannHypothesis is asserted without its premise. -/
theorem replay : (LogDerivPositivity → RiemannHypothesis) ∧ ¬ LogDerivPositivity :=
  ⟨logDerivPositivity_implies_RH, ATK.VarreduraHipoteses.nao_logDerivPositivity⟩

theorem row1103_refuted : ¬ LogDerivPositivity := replay.2

end ATK.Row1103ExactReplay

#print axioms ATK.Conditional.RiemannLogDerivative.logDerivPositivity_implies_RH
#print axioms ATK.VarreduraHipoteses.nao_logDerivPositivity
#print axioms ATK.Row1103ExactReplay.replay
#print axioms ATK.Row1103ExactReplay.row1103_refuted
