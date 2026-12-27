import ATK.ForaDaLinha

namespace ATK.ForaDaLinha

theorem external_RH_to_O1 (h : RiemannHypothesis) : IsEmpty ZeroFora :=
  riemann_iff_vazio.mp h

theorem replay_original_O1_consumer (h : RiemannHypothesis) : RiemannHypothesis :=
  riemann_iff_vazio.mpr (external_RH_to_O1 h)

#print axioms external_RH_to_O1
#print axioms replay_original_O1_consumer
end ATK.ForaDaLinha
