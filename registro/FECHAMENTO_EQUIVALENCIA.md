# Fechamento por equivalência global residual nodal

Gerado por `atk-kernel/mcnf/fechamento_equivalencia.py`. Grafo: 1062 regras de teoremas aceitos pelo kernel, 817 nós, 573 classes; 2664 enunciados provados sem hipótese, fecho positivo com 2667. Resíduo essencial B_H = {B10, B5, B7, B8, BSD, Beal/O2, L3, L4, L5, O1, O3, O4/PNP, O5, O7, O8}, μ = 15. Nenhum estado mudou.

| Família | Tipo | Situação | Nó | Tamanho da classe | Deriva de |
|---|---|---|---|---|---|
| B1 | obrigação | FECHADA_NO_GRAFO | `ATK.Conditional.Riemann.BaezDuarteCriterion` | 1 | — |
| B2 | obrigação | RESIDUAL | `FermatLastTheorem` | 3 | `ATK.ObligationChains.Beal_Caixas`; `ATK.BealFermatDescent.ExclusaoResidualDescida`; `∀ B, ATK.UnifiedObligations.bealCaixa B` |
| B3 | obrigação | FECHADA_NO_GRAFO | `ATK.Conditional.NavierStokes.EnstrophyBlowupCriterion ATK.LigacaoNS.modeloNS` | 1 | — |
| B4 | obrigação | FECHADA_NO_GRAFO | `ATK.Conditional.PvsNP.CookLevin ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT` | 1 | — |
| B5 | obrigação | RESIDUAL_ISOLADO | `ATK.Conditional.Hodge.KnownCases` | 1 | — |
| B6 | obrigação | RESIDUAL | `ATK.Conditional.BSD.GrossZagierKolyvagin ATK.BSDRefinada.modeloCompleto` | 1 | `ATK.Conditional.BSD.BSDRank ATK.BSDRefinada.modeloCompleto` |
| B7 | obrigação | RESIDUAL_ISOLADO | `ATK.Conditional.YangMills.OSReconstruction` | 1 | — |
| B8 | obrigação | RESIDUAL | `ATK.BealDarmonMerel.DarmonMerel` | 2 | `(ATK.DarmonMerelReducao.DMSq 9 ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → ` |
| O1 | obrigação | RESIDUAL | `ATK.Conditional.Riemann.UniformLogBound` | 5 | — |
| O1m | obrigação | RESIDUAL | `Filter.Tendsto ATK.Conditional.Riemann.DN Filter.atTop (nhds 0)` | 115 | `(⨅ N, ATK.ATKI.Defeito ATK.ATKI.wTexto ATK.ATKI.gTexto N) = `; `(⨅ N, ATK.Conditional.Riemann.DN N) = 0`; `ATK.Conditional.RiemannLogDerivative.LogDerivPositivity` |
| O2 | obrigação | RESIDUAL | `ATK.BealFermatDescent.ExclusaoResidualDescida` | 17 | `ATK.ObligationChains.Beal_Caixas`; `∀ B, ATK.UnifiedObligations.bealCaixa B` |
| O3 | obrigação | RESIDUAL_ISOLADO | `ATK.Conditional.NavierStokes.EnstrophyAPrioriBound` | 1 | — |
| O4 | obrigação | RESIDUAL | `ATK.Conditional.PvsNP.SATNotInP ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT` | 7 | — |
| O5 | obrigação | RESIDUAL_ISOLADO | `ATK.Conditional.Hodge.MiddleCodimension` | 1 | — |
| O6 | obrigação | RESIDUAL | `ATK.Conditional.BSD.RankOpen ATK.BSDRefinada.modeloCompleto` | 1 | `ATK.Conditional.BSD.BSDRank ATK.BSDRefinada.modeloCompleto` |
| O7 | obrigação | RESIDUAL | `ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto` | 2 | — |
| O8 | obrigação | RESIDUAL_ISOLADO | `ATK.Conditional.YangMills.ConstructiveYM4D` | 1 | — |
| L1 | obrigação | FECHADA_NO_REGISTRO | `ATK.LigacaoNS.modeloNS` | 1 | — |
| L2 | obrigação | FECHADA_NO_REGISTRO | `ATK.ModeloPNP.modeloPNP` | 1 | — |
| L3 | obrigação | RESIDUAL_ISOLADO | `ATK.Conditional.Hodge.HodgeModel` | 1 | — |
| L4 | obrigação | RESIDUAL_ISOLADO | `ATK.LigacaoBSD.modeloPosto` | 1 | — |
| L5 | obrigação | RESIDUAL_ISOLADO | `ATK.Conditional.YangMills.YMModel` | 1 | — |
| B9 | obrigação | FECHADA_NO_GRAFO | `ATK.BohrLandau.TeoremaBohrLandau` | 1 | — |
| B10 | obrigação | RESIDUAL | `ATK.BohrLandau.CrescimentoN` | 1 | — |
| Mod | obrigação | RESIDUAL | `ATK.LigacaoBSD.Modularidade` | 1 | `ATK.Conditional.BSD.BSDRank ATK.BSDRefinada.modeloCompleto`; `ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloComple`; `ATK.Conditional.BSD.RefinedOpen ATK.Intersections.BSDCertifi` |
| MW | obrigação | FECHADA_NO_REGISTRO | `ATK.LigacaoBSD.MordellWeil` | 1 | — |
| RH | raiz | RESIDUAL | `RiemannHypothesis` | 115 | `(⨅ N, ATK.ATKI.Defeito ATK.ATKI.wTexto ATK.ATKI.gTexto N) = `; `(⨅ N, ATK.Conditional.Riemann.DN N) = 0`; `ATK.Conditional.RiemannLogDerivative.LogDerivPositivity` |
| Beal | raiz | RESIDUAL | `ATK.Conditional.Beal.BealConjecture` | 17 | `ATK.ObligationChains.Beal_Caixas`; `∀ B, ATK.UnifiedObligations.bealCaixa B` |
| PNP | raiz | RESIDUAL | `ATK.LigacaoPNP.PneNP` | 7 | — |
| BSD | raiz | RESIDUAL | `ATK.LigacaoBSD.ClayBSD` | 6 | — |
| FLT | raiz | RESIDUAL | `FermatLastTheorem` | 3 | `ATK.ObligationChains.Beal_Caixas`; `ATK.BealFermatDescent.ExclusaoResidualDescida`; `∀ B, ATK.UnifiedObligations.bealCaixa B` |
