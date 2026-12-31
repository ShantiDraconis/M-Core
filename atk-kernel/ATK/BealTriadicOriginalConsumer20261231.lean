import ATK.BealTriadic20261231
import ATK.Termos

namespace ATK.BealTriadic

theorem original_producer_of_triadic (h : ExclusaoResidualDescidaTriadic) :
    ATK.Termos.Beal.produtor := descent_iff_triadic.mpr h

theorem replay_original_fecha (h : ExclusaoResidualDescidaTriadic) :
    ATK.Conditional.Beal.BealConjecture :=
  ATK.Termos.Beal.fecha (original_producer_of_triadic h)

#print axioms original_producer_of_triadic
#print axioms replay_original_fecha
end ATK.BealTriadic
