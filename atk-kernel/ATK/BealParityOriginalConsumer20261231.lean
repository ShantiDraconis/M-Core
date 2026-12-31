import ATK.BealParity20261231
import ATK.Termos

namespace ATK.BealParity

/-- Same untouched `Beal.fecha` consumer used by the original terminal root. -/
theorem original_producer_of_parity (h : ExclusaoResidualDescidaParity) :
    ATK.Termos.Beal.produtor := descent_iff_parity.mpr h

theorem replay_original_fecha (h : ExclusaoResidualDescidaParity) :
    ATK.Conditional.Beal.BealConjecture :=
  ATK.Termos.Beal.fecha (original_producer_of_parity h)

#print axioms original_producer_of_parity
#print axioms replay_original_fecha
end ATK.BealParity
