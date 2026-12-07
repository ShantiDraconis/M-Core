import ATK.FinalRoot
import ATK.NecessidadeRH

namespace ATK.RHExternalBridge
open ATK.Conditional.Riemann Filter Topology

theorem exact_limit (h : _root_.RiemannHypothesis) :
    Tendsto DN atTop (𝓝 0) :=
  ATK.NecessidadeRH.rh_iff_DN.mp h

theorem exact_infimum (h : _root_.RiemannHypothesis) :
    (⨅ N, DN N) = 0 :=
  ATK.NecessidadeRH.rh_iff_iInf_DN.mp h

theorem producer (h : _root_.RiemannHypothesis) :
    IsEmpty ATK.ForaDaLinha.ZeroFora :=
  ATK.ForaDaLinha.riemann_iff_vazio.mp h

end ATK.RHExternalBridge
#print axioms ATK.RHExternalBridge.exact_limit
#print axioms ATK.RHExternalBridge.exact_infimum
#print axioms ATK.RHExternalBridge.producer
