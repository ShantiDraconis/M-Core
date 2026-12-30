import ATK.Exact
import ATK.Conditional.Beal
import ATK.BSDRefinada

/-!
# Pontes residuais dentro de uma família (30/12/2026)

Duas arestas elementares que faltavam no grafo de equivalência global:

* Beal: `ATK.BealDescent.BealStatement` (= `ATK.Exact.Beal`) e
  `ATK.Conditional.Beal.GCDLowerBound` são o mesmo enunciado (troca de nomes de variáveis).
  Daí a classe residual de Beal implica `FermatLastTheorem` pela ponte já aceita
  `ATK.Exact.flt_of_beal`.
* BSD: no modelo completo, a igualdade de postos para toda curva implica a mesma
  igualdade restrita a posto analítico ≥ 2 (`RankOpenQ`).

Nenhum dos dois fecha obrigação: só mostra que FLT e `RankOpenQ` não são geradores
independentes do resíduo. Sem hipótese, sem axioma novo.
-/

namespace ATK.PontesResiduais

theorem bealStatement_iff_gcdLowerBound :
    ATK.BealDescent.BealStatement ↔ ATK.Conditional.Beal.GCDLowerBound := Iff.rfl

theorem bealConjecture_iff_exact :
    ATK.Conditional.Beal.BealConjectureQ ↔ ATK.Exact.Beal :=
  ATK.Conditional.Beal.beal_iff_gcdLowerBoundQ.trans bealStatement_iff_gcdLowerBound.symm

theorem flt_of_bealConjecture (h : ATK.Conditional.Beal.BealConjectureQ) : FermatLastTheorem :=
  ATK.Exact.flt_of_beal (bealConjecture_iff_exact.mp h)

theorem rankOpen_of_bsdRank :
    ATK.Conditional.BSD.BSDRankQ ATK.BSDRefinada.modeloCompleto →
      ATK.Conditional.BSD.RankOpenQ ATK.BSDRefinada.modeloCompleto := by
  intro h
  rw [ATK.Conditional.BSD.rankOpen_iff_eq]
  rw [ATK.Conditional.BSD.bsdRank_iff_eq] at h
  intro E _
  exact (h E).symm

end ATK.PontesResiduais

#print axioms ATK.PontesResiduais.bealStatement_iff_gcdLowerBound
#print axioms ATK.PontesResiduais.bealConjecture_iff_exact
#print axioms ATK.PontesResiduais.flt_of_bealConjecture
#print axioms ATK.PontesResiduais.rankOpen_of_bsdRank
