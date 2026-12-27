import BSDOriginalBridge61
import ATK.BSDRefinada

namespace BSDMeromorphicTransport61

theorem external_entire_O6 (hExt : ExternalEntireWeakBSD) :
    ATK.Conditional.BSD.RankOpen ATK.BSDRefinada.modeloCompleto :=
  entire_weakBSD_to_RankOpen _ hExt

theorem external_entire_B6 (hExt : ExternalEntireWeakBSD) :
    ATK.Conditional.BSD.GrossZagierKolyvagin ATK.BSDRefinada.modeloCompleto :=
  entire_weakBSD_to_GrossZagierKolyvagin _ hExt

theorem external_entire_rank_all (hExt : ExternalEntireWeakBSD) :
    ATK.Conditional.BSD.BSDRank ATK.BSDRefinada.modeloCompleto :=
  ATK.Conditional.BSD.bsd_rank_conditional (external_entire_B6 hExt) (external_entire_O6 hExt)

theorem external_entire_O7_consumer (hExt : ExternalEntireWeakBSD)
    (hRefined : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto) :
    ATK.BSDRefinada.ClayBSDCompleto :=
  (ATK.BSDRefinada.bsdFull_iff (entire_weakBSD_to_modularity hExt)
    (entire_weakBSD_to_mordellWeil hExt)).mp ⟨external_entire_rank_all hExt, hRefined⟩

#print axioms external_entire_O6
#print axioms external_entire_B6
#print axioms external_entire_rank_all
#print axioms external_entire_O7_consumer
end BSDMeromorphicTransport61
