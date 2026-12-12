import ATK.GeneratingLaws.Composition
import ATK.NSCriterio
namespace ATK.GeneratingLaws
/-- Exact residual proof bundle. Fields require actual proofs; no inhabitants asserted. -/
structure ResidualWitnesses (H : ATK.Termos.Ligacoes.L3) (Y : ATK.Termos.Ligacoes.L5) : Prop where
  w01 : LEP
  w02 : LCDU
  w03 : LEXP
  w04 : LRAC H
  w05 : LDAR H
  w06 : LCPB
  w07 : LCPS
  w08 : LIAA
  w09 : LRQ Y
  w10 : LELE Y

theorem derivedLCA {H Y} (w : ResidualWitnesses H Y) : LCA :=
  modularity_from_LIAA w.w08

def concreteModels (H : ATK.Termos.Ligacoes.L3) (Y : ATK.Termos.Ligacoes.L5) :
    ATK.ClosedMath.Models :=
  ⟨ATK.LigacaoNS.modeloNS, ATK.ModeloPNP.modeloPNP, ATK.ModeloPNP.SAT,
    H, ATK.BSDRefinada.modeloCompleto, Y⟩

theorem rootFromWitnesses {H Y} (w : ResidualWitnesses H Y)
    (rh : ATK.Termos.RH.produtor)
    (b4 : ATK.Termos.PNP.ponteB4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT) :
    ATK.FinalRoot.Raiz (concreteModels H Y) :=
  ATK.Termos.raiz_de_termos (concreteModels H Y) rh w.w01
    ATK.NSCriterio.criterio w.w02 b4 w.w03 w.w04 w.w05
    w.w06 w.w07 w.w08 w.w09 w.w10
end ATK.GeneratingLaws
#print axioms ATK.GeneratingLaws.derivedLCA
#print axioms ATK.GeneratingLaws.rootFromWitnesses
