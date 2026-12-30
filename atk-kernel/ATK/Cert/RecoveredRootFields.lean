import ATK.Termos
import ATK.Terminal.RH
import ATK.NSCriterio
import ATK.MordellWeilGeral

/-! Typed inputs to ATK.ClosedMathReal.LacunasQ. These are recovered terms,
not a construction of LacunasQ or a new proof of any terminal conjecture.
RH relies on the pinned external proof. Reproduce this module before promotion.
-/
namespace ATK.Cert.RecoveredRootFields

theorem rh : ATK.Termos.RH.produtorQ :=
  ATK.Terminal.RH.produtor_vazio

theorem nsB3 : ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS :=
  ATK.NSCriterio.criterio

theorem mordellWeil : ATK.LigacaoBSD.MordellWeil :=
  ATK.MordellWeilGeral.mordellWeil

theorem recovered :
    ATK.Termos.RH.produtorQ ∧
    ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS ∧
    ATK.LigacaoBSD.MordellWeil :=
  ⟨rh, nsB3, mordellWeil⟩

end ATK.Cert.RecoveredRootFields

#print axioms ATK.Cert.RecoveredRootFields.rh
#print axioms ATK.Cert.RecoveredRootFields.nsB3
#print axioms ATK.Cert.RecoveredRootFields.mordellWeil
#print axioms ATK.Cert.RecoveredRootFields.recovered
