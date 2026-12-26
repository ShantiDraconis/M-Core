import ATK.ZeroClasses.PontesRH

namespace ATK.ZeroClasses.NewmanOrderBridge
open ATK.ZeroClasses.PontesRH

theorem bridge_of_threshold
    (hzero : ZerosReais 0 ↔ RiemannHypothesis)
    (hthreshold : ∀ t : ℝ, ZerosReais t ↔ ΛdBN ≤ t) :
    PonteDeBruijnNewman :=
  hzero.symm.trans (hthreshold 0)

theorem threshold_forward
    (hb : BddBelow {t : ℝ | ZerosReais t}) (t : ℝ)
    (ht : ZerosReais t) : ΛdBN ≤ t :=
  csInf_le hb ht

theorem threshold_backward
    (hmono : ∀ t s : ℝ, t ≤ s → ZerosReais t → ZerosReais s)
    (hattain : ZerosReais ΛdBN) (t : ℝ)
    (ht : ΛdBN ≤ t) : ZerosReais t :=
  hmono ΛdBN t ht hattain

theorem threshold_exact
    (hb : BddBelow {t : ℝ | ZerosReais t})
    (hmono : ∀ t s : ℝ, t ≤ s → ZerosReais t → ZerosReais s)
    (hattain : ZerosReais ΛdBN) :
    ∀ t : ℝ, ZerosReais t ↔ ΛdBN ≤ t :=
  fun t => ⟨threshold_forward hb t, threshold_backward hmono hattain t⟩

end ATK.ZeroClasses.NewmanOrderBridge

#print axioms ATK.ZeroClasses.NewmanOrderBridge.bridge_of_threshold
#print axioms ATK.ZeroClasses.NewmanOrderBridge.threshold_forward
#print axioms ATK.ZeroClasses.NewmanOrderBridge.threshold_backward
#print axioms ATK.ZeroClasses.NewmanOrderBridge.threshold_exact
