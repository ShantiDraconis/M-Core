import ATK.ClosedMathReal
import ATK.LigacaoPNP
import ATK.Conditional.Beal
import ATK.Conditional.Hodge
import ATK.Conditional.NavierStokes
import ATK.Conditional.YangMills
import ATK.Conditional.BSD

/-!
# Transportes entre as formas clássicas e as formas `Q` (convenção do #461)

Convenção canônica do main: o nome principal `X` carrega o enunciado clássico; a formulação
qualificada (zero orientado `QualifiedZero`, margem, tolerância de máquina) é `XQ`.

Cada transporte abaixo é bidirecional (`X ↔ XQ`). Hipóteses: nenhuma além dos parâmetros
do próprio enunciado (o modelo `M`, a linguagem `L`, os modelos `H`, `Y`). Nenhuma das
equivalências fecha folha: elas só garantem que provar uma forma é provar a outra.
-/

namespace ATK.TransportesClassicaQ

open ATK.Conditional

theorem rh : ATK.Termos.RH.produtor ↔ ATK.Termos.RH.produtorQ :=
  ATK.Termos.RH.produtor_iff_empty.symm

theorem beal : Beal.BealConjecture ↔ Beal.BealConjectureQ :=
  Beal.beal_iff_classical.symm

theorem hodge (M : Hodge.HodgeModel.{u, v}) :
    Hodge.HodgeConjecture M ↔ Hodge.HodgeConjectureQ M :=
  (Hodge.hodgeClassical_iff M).symm

theorem middle (M : Hodge.HodgeModel.{u, v}) :
    Hodge.MiddleCodimension M ↔ Hodge.MiddleCodimensionQ M :=
  (Hodge.middleClassical_iff M).symm

theorem blowup (M : NavierStokes.NSModel.{u}) :
    NavierStokes.EnstrophyBlowupCriterion M ↔ NavierStokes.EnstrophyBlowupCriterionQ M :=
  (NavierStokes.EnstrophyBlowupCriterion_iff_classical M).symm

theorem apriori (M : NavierStokes.NSModel.{u}) :
    NavierStokes.EnstrophyAPrioriBound M ↔ NavierStokes.EnstrophyAPrioriBoundQ M :=
  (NavierStokes.EnstrophyAPrioriBound_iff_real M).symm

theorem clayYM (M : YangMills.YMModel.{u, v, w}) :
    YangMills.ClayYM M ↔ YangMills.ClayYMQ M :=
  (YangMills.clayYM_iff_classical M).symm

theorem constructiveYM4D (M : YangMills.YMModel.{u, v, w}) :
    YangMills.ConstructiveYM4D M ↔ YangMills.ConstructiveYM4DQ M :=
  (YangMills.constructiveYM4D_iff_classical M).symm

theorem bsdRank (M : BSD.BSDModel.{u}) : BSD.BSDRank M ↔ BSD.BSDRankQ M :=
  (BSD.bsdRank_iff_eq M).symm

theorem rankOpen (M : BSD.BSDModel.{u}) : BSD.RankOpen M ↔ BSD.RankOpenQ M :=
  (BSD.rankOpen_iff_eq M).symm

theorem emP (L : ATK.LigacaoPNP.Linguagem) : ATK.LigacaoPNP.EmP L ↔ ATK.LigacaoPNP.EmPQ L :=
  ATK.LigacaoPNP.emPClassical_iff L

/-- `P ≠ NP` com a classe P na forma de tolerância de máquina: mesma proposição que a clássica. -/
theorem pneNP_tolerancia :
    ATK.LigacaoPNP.PneNP ↔
      {L | ATK.LigacaoPNP.EmPQ L} ≠
        {L | ∃ V, ATK.LigacaoPNP.EmPQ V ∧ ∃ q : Polynomial ℕ,
          ∀ w, w ∈ L ↔ ∃ c : ATK.LigacaoPNP.Palavra,
            c.length ≤ q.eval w.length ∧ ATK.LigacaoPNP.par w c ∈ V} := by
  have h : ∀ L, ATK.LigacaoPNP.EmP L ↔ ATK.LigacaoPNP.EmPQ L := ATK.LigacaoPNP.emPClassical_iff
  unfold ATK.LigacaoPNP.PneNP ATK.LigacaoPNP.classeP ATK.LigacaoPNP.classeNP ATK.LigacaoPNP.EmNP
  simp only [h]

theorem lacunas {H : Hodge.HodgeModel.{0, 0}} {Y : YangMills.YMModel.{0, 0, 0}} :
    ATK.ClosedMathReal.Lacunas H Y ↔ ATK.ClosedMathReal.LacunasQ H Y :=
  ATK.ClosedMathReal.lacunasQ_iff.symm

end ATK.TransportesClassicaQ

#print axioms ATK.TransportesClassicaQ.rh
#print axioms ATK.TransportesClassicaQ.beal
#print axioms ATK.TransportesClassicaQ.hodge
#print axioms ATK.TransportesClassicaQ.middle
#print axioms ATK.TransportesClassicaQ.blowup
#print axioms ATK.TransportesClassicaQ.apriori
#print axioms ATK.TransportesClassicaQ.clayYM
#print axioms ATK.TransportesClassicaQ.constructiveYM4D
#print axioms ATK.TransportesClassicaQ.bsdRank
#print axioms ATK.TransportesClassicaQ.rankOpen
#print axioms ATK.TransportesClassicaQ.emP
#print axioms ATK.TransportesClassicaQ.pneNP_tolerancia
#print axioms ATK.TransportesClassicaQ.lacunas
