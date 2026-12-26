import ATK.VarreduraHipoteses
import ATK.Conditional.RiemannLogDerivative

/-! # Certificado da linha 1103 do registro mestre: replay no consumidor original (regra 5, 26/12) -/

namespace ATK.Replay1103

/-- Linha 1103: a hipótese do consumidor `logDerivPositivity_implies_RH` é refutada no kernel. -/
theorem replay_1103 : ¬ ATK.Conditional.RiemannLogDerivative.LogDerivPositivity :=
  ATK.VarreduraHipoteses.nao_logDerivPositivity

/-- O consumidor original continua aceito, com a premissa agora refutada (rota eliminada). -/
theorem replay_1103_consumidor :
    (ATK.Conditional.RiemannLogDerivative.LogDerivPositivity → RiemannHypothesis) ∧
      ¬ ATK.Conditional.RiemannLogDerivative.LogDerivPositivity :=
  ⟨ATK.Conditional.RiemannLogDerivative.logDerivPositivity_implies_RH, replay_1103⟩

end ATK.Replay1103

#print axioms ATK.Replay1103.replay_1103
#print axioms ATK.Replay1103.replay_1103_consumidor
