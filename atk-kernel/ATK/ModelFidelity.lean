import ATK.Conditional.Hodge
import ATK.Conditional.YangMills

namespace ATK.ModelFidelity
open ATK.Conditional.Hodge
open ATK.Conditional.YangMills

def vacuousHodge : HodgeModel where
  Variety := Unit
  SmoothProjective := fun _ => False
  dim := fun _ => 0
  Class := fun _ _ => Unit
  IsHodge := fun _ => True
  IsAlgebraic := fun _ => False

theorem vacuous_hodge_closed : HodgeConjecture vacuousHodge := by
  intro X hX p a ha
  exact False.elim hX

def vacuousYM : YMModel where
  Group := Unit
  CompactSimple := fun _ => False
  Euclidean := Unit
  OSAxioms := fun _ _ => False
  ClusterRate := fun _ _ => False
  Quantum := Unit
  reconstruct := fun _ => ()
  IsQuantumYM := fun _ _ => False
  GapAtLeast := fun _ _ => False

theorem vacuous_ym_closed : ClayYM vacuousYM := by
  intro G hG
  exact False.elim hG

end ATK.ModelFidelity

#print axioms ATK.ModelFidelity.vacuous_hodge_closed
#print axioms ATK.ModelFidelity.vacuous_ym_closed
