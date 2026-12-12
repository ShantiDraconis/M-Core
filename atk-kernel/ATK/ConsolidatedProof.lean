import ATK.Termos
import ATK.FinalRootSystemWitness
import ATK.BSDContinuationBound
import ATK.Intersections.NS_YM_Contraction
import ATK.Intersections.Beal_BSD_Arithmetic
import ATK.Intersections.Hodge_BSD_Cycles
import ATK.Intersections.PNP_Beal_Discrete
import ATK.Intersections.NS_Hodge_Decomposition
import ATK.Intersections.Hodge_YM_Curvature
import ATK.Intersections.BSD_YM_Spectral

/-!
# Consolidated historical proof chain
Historical index: docs/FINAL_ROOT_RECOVERY_INDEX.json
Residual queue: docs/FINAL_ROOT_RESIDUAL_WORK_QUEUE.json
BSD certificates: certificates/bsd/LOCAL_EULER_0a765de.json,
certificates/bsd/GLOBAL_EULER_0c1587e.json.
Recovered witness source: 54a27637a1d1b9b918bfa0ea592d4af9296adeac.
Intersection source: 105658d2141fc065ec4d321ef52813bad16fb4fa.
The imports preserve historical proof terms rather than copying them.
RH is an explicit external input, not a newly asserted axiom.
No unconditional mathematical closure is claimed.
-/
namespace ATK.ConsolidatedProof
open ATK.Termos

theorem historical_witness : ATK.FinalRootSystemWitness.RecoveredWitness :=
  ATK.FinalRootSystemWitness.recovered_witness

theorem final_root_of_exact_terms (M : ATK.ClosedMath.Models)
    (rh : RH.produtor) (beal : Beal.produtor)
    (nsBridge : NS.ponteB3 M.ns) (ns : NS.produtorO3 M.ns)
    (pnpBridge : PNP.ponteB4 M.cx M.sat) (pnp : PNP.produtorO4 M.cx M.sat)
    (hodgeBridge : Hodge.ponteB5 M.hodge) (hodge : Hodge.produtorO5 M.hodge)
    (bsdBridge : BSD.ponteB6 M.bsd) (bsdRank : BSD.produtorO6 M.bsd)
    (bsdRefined : BSD.produtorO7 M.bsd)
    (ymBridge : YM.ponteB7 M.ym) (ym : YM.produtorO8 M.ym) :
    ATK.FinalRoot.Raiz M :=
  ATK.Termos.raiz_de_termos M rh beal nsBridge ns pnpBridge pnp
    hodgeBridge hodge bsdBridge bsdRank bsdRefined ymBridge ym

end ATK.ConsolidatedProof
#print axioms ATK.ConsolidatedProof.historical_witness
#print axioms ATK.ConsolidatedProof.final_root_of_exact_terms
