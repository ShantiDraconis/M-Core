# Equivalência global residual nodal (29/12/2026)

Grafo: 618 teoremas `↔` do kernel, 164 ativos (sem hipótese aberta). Resultado: **0 campos fechados por equivalência**; VERIFIED continuam `nsB3` e `mordellWeil`; 12 abertos; FINAL_ROOT 0/7.

Equivalência transporta verdade, não cria. Cada classe abaixo fecha inteira com um único termo de qualquer nó dela.

| Campo | Estado | Classe ativa (nós intercambiáveis) | Funde com, se provar |
|---|---|---|---|
| rh | OPEN_MATH | RiemannHypothesis; Lacunas.rh (lacuna_rh_iff); RH_TN (rh_iff_tn; RH_Edrei = MapaLacunas.rh_edrei); RH_DInf (dinf_iff_tn); ∀ T, RHAte T → RHAte (T+δ), δ>0 (PontesRH.passo_iff_rh); positividade de Lagarias (positividade_iff_RH_de; RecLagarias provado); monotonia de |ξ| em σ>1/2 (monotonia_iff_RH_de; RecMonotonia provado); TaxaDN σ₀ (2σ₀−1), 1/2<σ₀<1 (BDTheta.rh_iff_taxa_de_piso; PisoPonderado provado); FaixaLivre (1/2) 1 (QuasiRiemann.rh_iff_faixa; ZeroLivreAcima 1 provado); equador do toro, r≠0 (ClosedMath.rh_iff_equador) | NecessidadeRH → DN → 0, dInf = 0, EntradasNecessidade; PonteRodgersTao → ΛdBN = 0; DeBruijnNaoVazio ∧ NewmanLimitado ∧ DeBruijnMonotono → Λ ≤ 0, Λ = 0; QuasiRH → FaixaLivre (1/2) (7/8) |
| beal | OPEN_MATH | BealConjecture; Lacunas.beal (lacuna_beal_iff); ∀ …, ¬ ObstrucaoBeal | FermatLastTheorem → ExclusaoMdcPequeno, ExclusaoMdcPequenoPairwise, GCDLowerBoundSmallExponents, ResidualMdcAteDois; DarmonMerel → ExclusaoResidualDM; FermatLastTheorem ∧ DarmonMerel → ExclusaoResidualFinal |
| nsB3 | VERIFIED | ATK.NSCriterio.criterio |  |
| nsO3 | OPEN_MATH | ClayStatementA modeloNS; ¬ ObstrucaoNS modeloNS; Prova (ns modeloNS); clayA_iff (fidelidade) | EnstrofiaGlobal → EnstrophyAPrioriBound modeloNS (produtorO3_iff) |
| pnp | OPEN_MATH | PneNP; P ≠ NP (pneNP_iff_fc); SATNotInP modeloPNP SAT; ¬ (SAT ∈ P); ¬ ObstrucaoPNP; produtorO4; Lacunas.pnp (lacuna_pnp_iff) |  |
| modularidade | PROOF_REQUIRED | Modularidade; ∀ E elíptica, ∃ F, Continuacao E F (modularidade_iff_continuation) |  |
| mordellWeil | VERIFIED | ATK.MordellWeilGeral.mordellWeil |  |
| bsdB6 | PROOF_REQUIRED | ponteB6 modeloCompleto; ∀ E, PecaB6 E (b6_iff_pecas) |  |
| bsdO6 | OPEN_MATH | produtorO6; ∀ E, PecaO6 E; RankOpen |  |
| bsdO7 | OPEN_MATH | produtorO7; ∀ E, PecaO7 E; RefinedOpen ↔ BSDRefinada |  |
| hodgeB5 | PROOF_REQUIRED | ponteB5 H; ∀ X p, PecaB5 H X p |  |
| hodgeO5 | OPEN_MATH | produtorO5 H; ∀ X p, PecaO5 H X p | KnownCases H → HodgeConjecture H ↔ produtorO5 H (hodge_residuo) |
| ymB7 | PROOF_REQUIRED | ponteB7 Y; ∀ G, PecaB7 Y G |  |
| ymO8 | OPEN_MATH | produtorO8 Y; ∀ G, PecaO8 Y G | OSReconstruction Y ∧ OSConverse Y → ClayYM Y ↔ produtorO8 Y (ym_iff_O8) |

Entre problemas não há aresta ativa: FINAL_ROOT é produto (∧) dos fatores. Candidatos a âncora rejeitados: prova externa (grh-lean), explosão, dicotomias de terceiro excluído e modelos vazios.
