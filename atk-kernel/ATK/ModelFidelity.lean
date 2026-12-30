import Mathlib.Tactic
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

theorem vacuous_hodge_closed : HodgeConjectureQ vacuousHodge := by
  apply (hodgeClassical_iff vacuousHodge).mpr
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

theorem vacuous_ym_closed : ClayYMQ vacuousYM := by
  apply (clayYM_iff_classical vacuousYM).mpr
  intro G hG
  exact False.elim hG

end ATK.ModelFidelity

#print axioms ATK.ModelFidelity.vacuous_hodge_closed
#print axioms ATK.ModelFidelity.vacuous_ym_closed

namespace ATK.ModelFidelity
open ATK.Conditional.Hodge
open ATK.Conditional.YangMills

def trivialHodge : HodgeModel where
  Variety := Unit
  SmoothProjective := fun _ => True
  dim := fun _ => 4
  Class := fun _ _ => Unit
  IsHodge := fun _ => True
  IsAlgebraic := fun _ => True

theorem nonempty_trivial_hodge :
    (∃ X, trivialHodge.SmoothProjective X) ∧ HodgeConjectureQ trivialHodge := by
  exact ⟨⟨(), True.intro⟩, (hodgeClassical_iff trivialHodge).mpr (fun _ _ _ _ _ => True.intro)⟩

def trivialYM : YMModel where
  Group := Unit
  CompactSimple := fun _ => True
  Euclidean := Unit
  OSAxioms := fun _ _ => True
  ClusterRate := fun _ _ => True
  Quantum := Unit
  reconstruct := fun _ => ()
  IsQuantumYM := fun _ _ => True
  GapAtLeast := fun _ _ => True

theorem nonempty_trivial_ym :
    (∃ G, trivialYM.CompactSimple G) ∧ ClayYMQ trivialYM := by
  refine ⟨⟨(), True.intro⟩, ?_⟩
  apply (clayYM_iff_classical trivialYM).mpr
  intro G hG
  exact ⟨(), True.intro, 1, by norm_num, True.intro⟩

end ATK.ModelFidelity
#print axioms ATK.ModelFidelity.nonempty_trivial_hodge
#print axioms ATK.ModelFidelity.nonempty_trivial_ym
