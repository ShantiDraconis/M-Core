# Varredura das hipóteses do main (22/12)

Fonte: `atk-kernel/scripts/HypothesisSweep.lean` sobre `ATK` + `ATKExtra` (main em d31c06b).
Nenhum `axiom` nos namespaces do projeto. 91 proposições fechadas aparecem como hipótese explícita de teoremas.

| Classe | Quantas |
|---|---|
| (a) provada no kernel | 2 |
| (b) refutada no kernel | 1 |
| (c) equivalente ou mais forte que um w_i, aberta | 43 |
| (c) negação de um w_i (hipótese de refutação) | 7 |
| (c) teorema publicado, ainda não formalizado | 35 |
| (c) certificado numérico externo | 3 |

Descarregadas: 3 de 91 (`ATK.VarreduraHipoteses`; `ATK.ObligationChains.rh_edrei`, 22/12/2026).
* `BaezDuarteCriterion` — (a): já é teorema (`baezDuarteCriterion`); 7 teoremas a usam.
* `RH_Edrei` (elo RH.2, `RH → TN`) — (a): já é teorema (`ATK.XiCresc.tn_de_rh`); descarregada em `ATK.ObligationChains.rh_edrei`, com `rh_iff_tn_incond`, `nao_rh_de_menor_incond`, `nao_rh_de_janela_incond` e `ATK.JanelasOrdemK.nao_rh_de_janelaK_incond`.
* `LogDerivPositivity` — (b): falsa, `Re(ζ′/ζ)(2) = −Σ Λ(n)/n² < 0`; a rota `logDerivPositivity_implies_RH` é vácua.

As 35 de classe (c-ext) são teoremas da literatura (modularidade, Mordell–Weil, Darmon–Merel, Hadamard, Riemann–von Mangoldt, Hardy, existência local de NS…): verdadeiras, mas a prova não está na Mathlib nem no ATK. Cada uma é uma lacuna de formalização, não uma hipótese aberta.

| Hipótese | Teoremas | Classe | w_i | Resultado / ligação |
|---|---|---|---|---|
| `ATK.Conditional.Riemann.BaezDuarteCriterion` | 7 | a | RH | descarregada: ATK.BaezDuarteBridge.baezDuarteCriterion (teorema) |
| `ATK.Conditional.RiemannLogDerivative.LogDerivPositivity` | 1 | b | RH | refutada: ATK.VarreduraHipoteses.nao_logDerivPositivity (Re ζ′/ζ(2) < 0) |
| `ATK.ProdutorO1.CertD256` | 5 | c-num | RH | D₂₅₆ ≤ 0,00823372 (intervalar externo) |
| `ATK.ProdutorO1.CertD3` | 3 | c-num | RH | D₃ ≤ 0,0939 (intervalar externo) |
| `ATK.AtaqueRH.SinalNegativo` | 1 | c-num | RH | verdadeira: Ξ(14,14) = −7,27e−6 ± 6e−62 (Arb) |
| `ATK.Termos.Beal.refutacao` | 1 | c-neg | Beal | ¬Beal |
| `ATK.AtaqueNS.Explosao` | 2 | c-neg | NS | ¬NS (explosão) |
| `ATK.NSBridge.FCBreakdownR3` | 2 | c-neg | NS | ¬NS (explosão) |
| `ATK.ZeroClasses.Hipotetico.HFora` | 14 | c-neg | RH | ¬RH (naoRH_iff) |
| `ATK.ZerosTruncados.ZeroForaDaLinha` | 8 | c-neg | RH | ¬RH (naoRH_iff) |
| `ATK.ZeroClasses.Forcar.Hext` | 3 | c-neg | RH | ¬RH com infinitos zeros fora (mais forte que ¬RH) |
| `ATK.Termos.RH.refutacao` | 1 | c-neg | RH | ¬RH (naoRH_iff) |
| `ATK.LigacaoBSD.ClayBSD` | 4 | c-w | BSD | enunciado BSD; aberto |
| `ATK.GeneratingLaws.LIAA` | 1 | c-w | BSD | enunciado BSD; aberto |
| `ATK.LigacaoBSDTestes.ClayBSDTaylor` | 1 | c-w | BSD | enunciado BSD; aberto |
| `ATK.Conditional.Beal.BealConjecture` | 6 | c-w | Beal | equivalente a Beal ou ao residual de Beal; Π⁰₁ aberto |
| `ATK.Conditional.Beal.GCDLowerBoundSmallExponents` | 5 | c-w | Beal | equivalente a Beal ou ao residual de Beal; Π⁰₁ aberto |
| `ATK.BealCompleto.ExclusaoResidualFinal` | 3 | c-w | Beal | equivalente a Beal ou ao residual de Beal; Π⁰₁ aberto |
| `ATK.ObligationChains.Beal_Caixas` | 2 | c-w | Beal | equivalente a Beal ou ao residual de Beal; Π⁰₁ aberto |
| `ATK.BealFermatDescent.ExclusaoResidualDescida` | 1 | c-w | Beal | equivalente a Beal ou ao residual de Beal; Π⁰₁ aberto |
| `ATK.BealDescent.BealStatement` | 1 | c-w | Beal | equivalente a Beal ou ao residual de Beal; Π⁰₁ aberto |
| `ATK.BealResidual.ExclusaoResidual` | 1 | c-w | Beal | equivalente a Beal ou ao residual de Beal; Π⁰₁ aberto |
| `ATK.BealFermatDescent.ExclusaoResidualDescidaPairwise` | 1 | c-w | Beal | equivalente a Beal ou ao residual de Beal; Π⁰₁ aberto |
| `ATK.Exact.Beal` | 1 | c-w | Beal | equivalente a Beal ou ao residual de Beal; Π⁰₁ aberto |
| `ATK.PonteNS.EnstrofiaGlobal` | 5 | c-w | NS | regularidade global; aberto |
| `ATK.GeneratingLaws.LCDU` | 2 | c-w | NS | regularidade global; aberto |
| `ATK.AtaquePvsNP.NPnaoEmPpoly` | 2 | c-w | PNP | NP ⊄ P/poly (mais forte que P≠NP); aberto |
| `ATK.Conditional.Riemann.UniformLogBound` | 12 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.Termos.RH.produtor` | 8 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ObligationChains.RH_TN` | 6 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ObligationChains.RH_Edrei` | 5 | a | RH | descarregada: ATK.ObligationChains.rh_edrei (= ATK.XiCresc.tn_de_rh) |
| `ATK.Termos.Beal.produtor` | 4 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.Discovery.Produtores.ProdutorGanho` | 3 | c-w | RH | ganho D_n/(n+2) ≤ D_n − D_{n+1} do defeito do texto; aberto |
| `ATK.ZeroClasses.PiLiRH.ThetaLog3` | 2 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.QuasiRiemann.QuasiRH` | 2 | c-w | RH | aberto (mais fraco que RH, não provado) |
| `ATK.Discovery.Produtores.ProdutorCotaLog` | 2 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.DiagonalWitness.ApproximationWitness` | 2 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.O1Hypothetical.TerminalLimit` | 2 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.Discovery.Produtores.ProdutorContracao` | 2 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.NecessidadeBD.EntradasNecessidade` | 2 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ZeroClasses.VonKoch.VonKochFraco` | 2 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ClosedMath.Terminal.Criterio` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ZeroClasses.BDTheta.PisoPonderado` | 1 | c-w | RH | piso ponderado; aberto |
| `ATK.Conditional.Riemann.GapCertificate` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ZeroClasses.Koch.PiLog` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.AdaptiveRoutes.ArbitraryAccuracy` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ZeroClasses.PsiRH.PsiLog3` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.Discovery.Produtores.ProdutorPrecisoes` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ZeroClasses.Mertens.MertensFraco` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ZeroClasses.PontesRH.HilbertPolya` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.Riemann.ConcreteBDUniformLogBound` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.Discovery.Produtores.ProdutorInfinitesimal` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ObligationChains.RH_DInf` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ZeroClasses.Koch.PsiLog2` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.RHThresholdGain.ThresholdGain` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.ZeroClasses.PiLiRH.PiLog2` | 1 | c-w | RH | equivalente ou mais forte que RH; aberto |
| `ATK.LigacaoBSD.Modularidade` | 12 | c-ext | BSD | teorema publicado, não formalizado: modularidade (Wiles, BCDT) |
| `ATK.LigacaoBSD.MordellWeil` | 6 | c-ext | BSD | teorema publicado, não formalizado: Mordell–Weil |
| `ATK.FC.HasseWeil.HasseWeilQ` | 5 | c-ext | BSD | teorema publicado, não formalizado: continuação de L(E,s) (modularidade) |
| `ATK.PonteCoefCurva32.FatoresPadrao` | 4 | c-ext | BSD | teorema publicado, não formalizado: multiplicatividade de Hecke (curva congruente) |
| `ATK.FC.BSD.MordellWeilQ` | 4 | c-ext | BSD | teorema publicado, não formalizado: Mordell–Weil |
| `ATK.BSDInvariantes.MordellWeilFraco` | 2 | c-ext | BSD | teorema publicado, não formalizado: Mordell–Weil fraco |
| `ATK.PonteBSDRestante.CotaHasseGeral` | 1 | c-ext | BSD | teorema publicado, não formalizado: cota de Hasse |
| `ATK.PonteBSDRestante.ModularidadeGeral` | 1 | c-ext | BSD | teorema publicado, não formalizado: modularidade |
| `ATK.BealDarmonMerel.DarmonMerel` | 9 | c-ext | Beal | teorema publicado, não formalizado: Darmon–Merel + BCDT |
| `ATK.BridgeReduction.FLTPrimosGeCinco` | 3 | c-ext | Beal | teorema publicado, não formalizado: FLT (Wiles) |
| `ATK.BealConfronto.Cubos33` | 2 | c-ext | Beal | teorema publicado, não formalizado: Aⁿ+Bⁿ≠C³ até 10⁹ (literatura) |
| `ATK.BealDarmonMerel.DarmonMerelSq` | 1 | c-ext | Beal | teorema publicado, não formalizado: Darmon–Merel |
| `ATK.BealDarmonMerel.DarmonMerelCube` | 1 | c-ext | Beal | teorema publicado, não formalizado: Darmon–Merel |
| `ATK.Fracoes.Chi.PonteDarmonGranville` | 1 | c-ext | Beal | teorema publicado, não formalizado: Darmon–Granville |
| `ATK.BealConfronto.DMQuadZ` | 1 | c-ext | Beal | teorema publicado, não formalizado: Darmon–Merel |
| `ATK.BealConfronto.DMCuboZ` | 1 | c-ext | Beal | teorema publicado, não formalizado: Darmon–Merel |
| `ATK.NSReducao.DesigualdadeEnergia` | 1 | c-ext | NS | teorema publicado, não formalizado: desigualdade de energia |
| `ATK.NSReducao.Continuacao` | 1 | c-ext | NS | teorema publicado, não formalizado: critério de continuação |
| `ATK.NSReducao.ExistenciaLocal` | 1 | c-ext | NS | teorema publicado, não formalizado: existência local |
| `ATK.NSReducao.Unicidade` | 1 | c-ext | NS | teorema publicado, não formalizado: unicidade |
| `ATK.AtaquePvsNP.PemPpoly` | 2 | c-ext | PNP | teorema publicado, não formalizado: P ⊆ P/poly |
| `ATK.ContracaoDN.PisoLog` | 8 | c-ext | RH | teorema publicado, não formalizado: piso de Burnol D_N ≥ c/log N |
| `ATK.TruncToep.Csordas` | 4 | c-ext | RH | teorema publicado, não formalizado: lema de Csordas–Norfolk–Varga |
| `ATK.BohrLandau.CrescimentoN` | 4 | c-ext | RH | teorema publicado, não formalizado: N(T)/T → ∞ |
| `ATK.ProdutorO1Burnol.PisoBurnol` | 3 | c-ext | RH | teorema publicado, não formalizado: piso de Burnol sob RH |
| `ATK.ZeroClasses.PontesRH.PonteRodgersTao` | 2 | c-ext | RH | teorema publicado, não formalizado: Rodgers–Tao Λ ≥ 0 |
| `ATK.FechamentoO1.LittlewoodSobRH` | 1 | c-ext | RH | teorema publicado, não formalizado: Littlewood sob RH |
| `ATK.ZeroClasses.Lagarias.RecLagarias` | 1 | c-ext | RH | teorema publicado, não formalizado: Lagarias (recíproca) |
| `ATK.ZeroClasses.PontesRH.PontePlattTrudgianLambda` | 1 | c-ext | RH | teorema publicado, não formalizado: Platt–Trudgian Λ ≤ 1/5 |
| `ATK.BohrLandau.TeoremaBohrLandau` | 1 | c-ext | RH | teorema publicado, não formalizado: Bohr–Landau |
| `ATK.ZeroClasses.Lagarias.RecMonotonia` | 1 | c-ext | RH | teorema publicado, não formalizado: Sondow–Dumitrescu |
| `ATK.FechamentoO1.HadamardXi` | 1 | c-ext | RH | teorema publicado, não formalizado: produto de Hadamard de ξ |
| `ATK.FechamentoO1.RiemannVonMangoldt` | 1 | c-ext | RH | teorema publicado, não formalizado: Riemann–von Mangoldt |
| `ATK.ZeroClasses.PontesRH.PonteDeBruijnNewman` | 1 | c-ext | RH | teorema publicado, não formalizado: de Bruijn–Newman |
| `ATK.AtaqueRH.TrocasInfinitas` | 1 | c-ext | RH | teorema publicado, não formalizado: Hardy: infinitos zeros na linha |
