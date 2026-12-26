import ATK.DeBruijnNewman
import ATK.DBNFechado
import ATK.DBNOrderReduction

namespace ATK.DBN
/-- Eliminates the bounded-below premise of Lambda_le_zero_of_rh entirely.
Concrete ATK 4.35 integration pending. -/
theorem Lambda_le_zero_of_rh_no_bddBelow (h : RiemannHypothesis) : Lambda ≤ 0 := by
  exact ATK.DBNOrderReduction.inf_le_zero_of_zero_mem S (rh_iff_zero_mem.mp h)
end ATK.DBN

namespace ATK.DBNF
open ATK.DBN
/-- Reuses the historically certified closedness of S. BddBelow S is not
needed: if S is unbounded below, upward closure implies S = univ.
Nonemptiness (de Bruijn) and upward closure remain independent premises. -/
theorem rh_iff_Lambda_le_zero_no_bddBelow
    (hne : S.Nonempty) (hup : ∀ s ∈ S, ∀ t, s ≤ t → t ∈ S) :
    RiemannHypothesis ↔ Lambda ≤ 0 := by
  exact ATK.DBNOrderReduction.rh_iff_inf_le_zero S RiemannHypothesis
    rh_iff_zero_mem hne isClosed_S hup
end ATK.DBNF
#print axioms ATK.DBN.Lambda_le_zero_of_rh_no_bddBelow
#print axioms ATK.DBNF.rh_iff_Lambda_le_zero_no_bddBelow
