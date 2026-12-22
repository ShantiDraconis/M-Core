import ATK.UCTF

namespace ATK.UMRFFinalRootGate

structure Obligations where
  rh : Prop
  beal : Prop
  ns : Prop
  pnp : Prop
  hodge : Prop
  bsdRank : Prop
  bsdLeading : Prop
  ym : Prop

def Closed (O : Obligations) : Prop :=
  O.rh ∧ O.beal ∧ O.ns ∧ O.pnp ∧ O.hodge ∧
  O.bsdRank ∧ O.bsdLeading ∧ O.ym

theorem assemble (O : Obligations)
    (a : O.rh) (b : O.beal) (c : O.ns) (d : O.pnp)
    (e : O.hodge) (f : O.bsdRank) (g : O.bsdLeading) (h : O.ym) :
    Closed O := ⟨a,b,c,d,e,f,g,h⟩

theorem reject_missing_rank (O : Obligations) (h : ¬ O.bsdRank) :
    ¬ Closed O := by
  intro hc
  exact h hc.2.2.2.2.2.1

theorem reject_missing_gap (O : Obligations) (h : ¬ O.ym) :
    ¬ Closed O := by
  intro hc
  exact h hc.2.2.2.2.2.2.2

#print axioms assemble
#print axioms reject_missing_rank
#print axioms reject_missing_gap

end ATK.UMRFFinalRootGate

namespace ATK.UMRFFinalRootGate
theorem projections (O : Obligations) (h : Closed O) :
    O.rh ∧ O.beal ∧ O.ns ∧ O.pnp ∧ O.hodge ∧ O.bsdRank ∧ O.bsdLeading ∧ O.ym := h

theorem obstruction (O : Obligations) :
    ¬ Closed O ↔
    (¬ O.rh ∨ ¬ O.beal ∨ ¬ O.ns ∨ ¬ O.pnp ∨ ¬ O.hodge ∨ ¬ O.bsdRank ∨ ¬ O.bsdLeading ∨ ¬ O.ym) := by
  classical
  unfold Closed
  simp only [not_and_or]

#print axioms projections
#print axioms obstruction
end ATK.UMRFFinalRootGate
