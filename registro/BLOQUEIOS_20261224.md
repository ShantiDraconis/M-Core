# Bloqueios da pesquisa — quantitativo (2026-12-24)

Base: main `f193e22d96`. Gerado por `scripts/bloqueios_varredura.py`; dados completos em `BLOQUEIOS_20261224.json`.

- **Total de bloqueios:** 757
- **Destravados nesta rodada:** 434
- **Restantes:** 324 (destraváveis sem matemática nova: 1; matemática aberta ou externa: 252)

## Por tipo (restantes)

| tipo | quantidade |
|---|---|
| PARAMETRO_OU_TERMO | 192 |
| ELO_FINAL_ROOT_ABERTO | 30 |
| WORKFLOW_STARTUP_FAILURE | 27 |
| WORKFLOW_FAILURE | 25 |
| OBRIGACAO_REGISTRO | 18 |
| HIPOTESE_NOMEADA | 12 |
| INFRA | 9 |
| WORKFLOW_NUNCA_RODOU | 5 |
| PR_ABERTO | 3 |
| WORKFLOW_CANCELLED | 2 |
| RAMO_A_FRENTE_DO_MAIN | 1 |

## Por classe operacional (restantes)

| classe | quantidade | o que é |
|---|---|---|
| MATEMATICA_ABERTA_OU_EXTERNA | 255 | exige matemática nova ou formalização que não está na Mathlib; vai ao motor de formalização |
| CI_GITHUB_ACTIONS | 59 | workflow do GitHub Actions; com BL-001 (startup_failure em todo workflow) nenhum job roda; a compilação e a auditoria seguem no Railway (atk-kernel-gate, mcore-lean-audit) |
| REPOSITORIO_SEM_MATEMATICA | 3 | arquivos, registro ou build do próprio repositório; destravável sem matemática nova |
| INTENCIONAL_NAO_MESCLAR | 3 | o próprio item pede para não mesclar; não é bloqueio do fluxo |
| CONTA_DO_TITULAR | 2 | só o dono da conta destrava (GitHub Actions, credenciais, tokens) |
| AMBIENTE_CONTORNADO | 1 | limite do ambiente das sessões, contornado pelo Railway |
| COORDENACAO_ENTRE_SESSOES | 1 | recurso compartilhado entre sessões; não trava o kernel |

## Por problema (restantes)

| problema | quantidade |
|---|---|
| GLOBAL | 74 |
| RH | 41 |
| YM | 40 |
| BSD | 40 |
| Hodge | 34 |
| NS | 31 |
| PNP | 30 |
| Poincare | 28 |
| Beal | 6 |

## Destravados nesta rodada

- OBRIGACAO_REGISTRO: `B1`
- OBRIGACAO_REGISTRO: `B2`
- REGISTRO_DIVERGENTE: `GLOBAL_STATE/B2`
- OBRIGACAO_REGISTRO: `B3`
- OBRIGACAO_REGISTRO: `B4`
- OBRIGACAO_REGISTRO: `L2`
- OBRIGACAO_REGISTRO: `B9`
- OBRIGACAO_REGISTRO: `MW`
- REGISTRO_DIVERGENTE: `GLOBAL_STATE/MW`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/BealParityResidual.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/ClassicalLogOrder.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/CoexistenciaResidual.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/ConcreteDissipationChain.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/ConcreteSolutionEvidence.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/ConstructiveCoverage.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/CookLevinB4/Reducao.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/CookLevinB4/Tableau.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/CookLevinFinal.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/CookLevinInicio.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/CookLevinMolde.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/CookLevinPrograma.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/CookLevinRestricao.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/CookLevinVerificador.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/DescargaCondicionais.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/FinalRootResidualAssembly.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/FinalRootSolutionChain.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/FinalRootUnifiedEvidence.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/FronteiraDN.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/IndependentLossProducer.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/InhabitationFrontier.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/ReciprocalFrontier.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/ResidualCriticalOrder.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/ResidualFiniteClosure.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/ResidualIntervalClosure.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/ResidualOperations.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/RouteExclusion.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/SD001CompleteAudit.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/UnifiedResidualDynamics.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/UniversalIndeterminacy.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/UniversalNonCircularity.lean`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/UniversalResidualIdentity.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ATKITeste.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/AdaptiveCore.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/AdaptiveRoutes.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/AnaliseInversao.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ArithmeticClosure.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/AuditoriaBelnapReal.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/AxiomAudit.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/AxiomaticRoot.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDContinuationBound.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDDirichletBound.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDE32CompletionBridge.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDE32OddReduction.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDE32PointSubgroup.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDE32PointTranslation.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDE32RefinedFrontier.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDE32SmoothSet.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDE32TamagawaCosets.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDEulerLocalCoefficients.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDEulerPointCount.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDGlobalEuler.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDLocalFactors.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDLocalPowerSeries.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDMinimalModelTransport.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDPointChangeEquiv.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDPointSmoothEquiv.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDRankUnconditionalBridge.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDReductionSmoothTransport.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDShaFiniteLayers.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDShaPrimaryTransport.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDUniversalCoefficientBound.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BealCaixasReflexao.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BealConfronto.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BealCrossSieve.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BealDescent.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BealFermat.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BealProducerComparison.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BealUniforme.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BilateralConvergence.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CadeiaCompleta.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Cert/RecoveredRootFields.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CertificadosZeta.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CertificateCompatibility.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CertificateIntegration.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Closure.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Closure/CrossAttack.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Closure/ExactBoundEvidence.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Closure/ExactCoverage.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Closure/ResidualEquivalences.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Closure/UniversalCore.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Closure/WeightedContraction.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ClosureLinks.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Coexistence.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Coexistencia.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CoexistenciaPontes.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ComplementaryBounds.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ComplementaryDynamics.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ComplementaryRoot.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ComporIncond.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CompressionFoundation.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ConcreteIndex.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ConcreteProofGraph.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ConcreteTerminalCertificate.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ConcreteVerification.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Conditional/BSDResearchProgram.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Conditional/NavierStokesResearchProgram.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Conditional/RiemannLogDerivative.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Conditional/YangMillsResearchProgram.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ConditionalClassification.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ConflictResolution.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ConsolidatedProof.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ContracaoMultiescala.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ConvergenceLedger.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CookLevinGen.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CookLevinJanela.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Correcao_20261012.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CrossDomainCoercivity.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CurvaCongruente.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/CycleElimination.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/DeclarationRegistry.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/DependencyClosure.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/DependencyNormalization.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/DependencyRanking.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/DiagonalWitness.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/DirectConvergence.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/DirectDissipation.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Discovery/Contracao.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Discovery/Habitante.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Discovery/Hilbert.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Discovery/Infinitesimal.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Discovery/LeisInfinitesimais.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Discovery/Operadores.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Discovery/Produtores.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Discovery/RhoMeio.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Discovery/Truncamento.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/DiscreteLoss.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/DuasFaces.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ElosFortalecidos.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/EnergiaFranel.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/EnergiaFranel/Cauda.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/EnergiaFranel/Franel.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/EnergiaFranel/Jordan.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/EnergiaFranelPonte.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Enstrophy.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/EsferaInversao.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/EvidenceCompression.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/EvidenciaCertificados.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Exact.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Experiments/CoexistenceKernel.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FCNavierStokes.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FDEClosure.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FermatAux.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalCertificate.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalRootClayBeal.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalRootDirect.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalRootDirectV2.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalRootReducedNine.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalRootSpec.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalRootSystem.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalRootSystemComplete.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalRootSystemTerminal.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalRootSystemWitness.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FrontierComposition.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/Audit.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/Composition.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/Core.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/FinalRoot.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/Generators.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LCA.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LCDU.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LCPB.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LCPS.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LDAR.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LELE.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LEP.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LEXP.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LIAA.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LRAC.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/LRQ.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/Operations.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/Operators.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeneratingLaws/ResidualWitnesses.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Gerador.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeradorArit.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeradorForm.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GeradorTM.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GlobalClosureGate.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GramCorrelacao.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GramMdc.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/GramSchur.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/HodgeAnalitico.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/HodgeCartas.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Horizon.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/HypergraphBSDExample.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/HypergraphTermination.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/HypotheticalClosed.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Incondicionais.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/IntegralCertificate.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Integrated/Closure.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Integrated/Connections.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Integrated/Foundations.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Integrated/HypergraphAudit.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Integrated/MaterialProofs.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Integrated/NumericClasses.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Integrated/Operators.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Integrated/Semantics.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/BSDCertifiedEdges.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/BSD_RankConnection.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/BSD_YM_Spectral.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/Beal_BSD_Arithmetic.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/HodgeLDAR.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/Hodge_BSD_Cycles.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/Hodge_CodimensionConnection.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/Hodge_YM_Curvature.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/NS_Hodge_Decomposition.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/NS_YM_Contraction.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/PNP_Beal_Discrete.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Intersections/ResidualTransportLemmas.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/JanelasOrdemK.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/JointFunctionals.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/KummerBernoulli.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LCDU/Pointwise.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LCDU/Tests.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LCDUTerminalComposition.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LacosGen.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LacosLp.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LaplacianoCiclo.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LiTruncado.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LiTruncadoPonte.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LogMajorantFinalProducer.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LogarithmicLoss.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LogicAudit.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/LogicaClassica.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MC04Audit.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MapaLacunas.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MathlibBridge/HodgeAffine.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MathlibBridge/HodgeAffinePoints.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MathlibBridge/HodgeChartTransition.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MathlibBridge/HodgeGluing.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MathlibBridge/HodgeLocalization.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MathlibBridge/HodgePrincipalOpen.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MathlibBridge/HodgePrincipalOpenTopology.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MathlibBridge/HodgeSchemePoints.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MathlibBridge/HodgeSchemePrincipalOpen.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/MissingParameters.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ModelFaithfulness.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ModelFidelity.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSBridge.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSControl.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSEnergyBarrier.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSLaminar.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSAltaOrdem.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSB3.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSClasse.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSContinuacao.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSCorte.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSCotaUniforme.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSDado.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSDuhamel.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSEnergia.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSEstimativas.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSExistencia.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSFisico.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSFourierBase.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSFraca.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSFracaFourier.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSIdent.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSL2.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSMild.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSPicard.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSPlancherel.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSPressao.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSSimetria.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSSuave.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSTempo.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSTrilinear.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NSR/NSUnicidade.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NS_YM_Contraction.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NormalizedWitness.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/O1Hypothetical.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ObligationChains.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Obstrucoes.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ObstrucoesNSYM.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ParameterCertificate.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ParametrosModelo.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/AffineTemporalDynamics.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/DifferentialReconvergence.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/DiscreteRepresentationRecovery.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/ModularReconvergence.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/PiStructuralAlgebra.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/PiTruncationCertified.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/PositionalPatternDynamics.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/PositionalTranslationDynamics.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/ReconvergenceBridge.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/ReconvergenceTheory.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/RuptureClosureWitnesses.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/TailProducers.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/ThirdDifferenceBound.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/TruncationPrimeOperators.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/TruncationTailDynamics.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/UnifiedResidualDynamics.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/UniversalInvariantWitnesses.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/UniversalRuptureTensor.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PiDigest/ZeroOneModels.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PonteBSDRestante.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PonteFreyMW.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PonteHodgeRestante.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PonteNS.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/PontoExato.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ProdutorO1.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ProdutorO1Burnol.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ProofFrontier.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ProofTermRegistry.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/QuantitativeClosure.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/QuasiRiemann.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/QuebraNaoRH.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RHCD3Insuficiente.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RHCaptureAlgebra.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RHCaptureAsymptotic.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RHConvergence.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RHEnergyAlgebra.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RHInternalGramBound.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RHSU219.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RHThresholdGain.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RecoveredComposition.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RecoveredResidualAttack.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RecoveredResidualFoundations.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RecoveryEvidenceIntegration.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RefutacaoTri.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ResidualFrontier.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ResidualFrontierRH.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ResidualFrontierRHPoli.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ResidualFrontierRotas.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ResidualModel.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ResidualResolution.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ResiduoMoebius.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ResiduoPontual.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ResiduoYM.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ResiduosExatos.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RotaNaoSuavizada.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Rotas.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RouteEmergence.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SD001BSDResidualThreshold.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SD001DiscreteGap.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SD001ExactParameters.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SD001Geometry.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SD001PrecisionGate.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SD001SemanticComposition.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SD001SphereTorus.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SD001TransportClaims.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SDLogic/Closure.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SDLogic/Equivalence.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SDLogic/Indeterminate.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SDLogic/Infinity.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SDLogic/Logic.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SDLogic/Meta.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SDLogic/Residual.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SDLogic/Transport.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SDLogic/Unity.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SDLogic/Zero.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SatNPMaquina.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SatNPSemantica.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ScaffoldHeegner.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ScaffoldHodge.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ScaffoldWightman.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SemanticAudit.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SemanticDependencyGraph.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SetaDN.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SpectralBridge.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SpectralCoexistence.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SpectralResidualLimit.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/StatusHonesto.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/StructuralCoverage.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/StructuralUniverse.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/StructuralWitness.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SubelosBeal.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SubelosOutros.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SubelosRH.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/SymmetricDissipation.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/TeoriaI.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/TerminalFoundation.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/TerminalLanguage.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/TerminalObligationAudit.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/TerminalWitnesses.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Transition.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/TransitiveDependencyGraph.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/TransversalSaturation.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/TruncamentoCauda.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/UCTF.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/UCTFFinalRoot.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/UMRFBSDAttack.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/UMRFFinalRootGate.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/UMRFRealBinding.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/UnifiedObligations.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/UnifiedPolarity.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/UniversalFormalism.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/UniversalNumericTower.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/UniversalResolution.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/VarreduraHipoteses.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/VerifiedRootComposition.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Veritas.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/VeritasWheel.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/YMFidelidade.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/YMFidelidadeTestemunhas.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/YMOsterwalderSchrader.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/YMWilsonLoop.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ZeroDeviation.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ZeroInfinito.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ZeroInfinityDuality.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ZerosTruncados.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ZetaTruncada.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATKClosureAudit.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATKExterno.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATKExtra.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/FINAL_ROOT/FINAL_ROOT.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSD.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BaezDuarteBridge.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ClosedMath.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Conditional.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Conditional/PvsNP.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/FinalRoot.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/ModeloPNP.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/NavierStokes.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/RiemannConcrete.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/Terminal/RH.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/XiTP.lean`
- DELTA_KERNEL_PENDENTE: `ATK.CookLevinPrograma`
- DELTA_KERNEL_PENDENTE: `ATK.CookLevinVerificador`
- DELTA_KERNEL_PENDENTE: `ATK.CookLevinFinal`
- INFRA: `BL-005`
- INFRA: `BL-006`
- INFRA: `BL-010`
- RAMO_A_FRENTE_DO_MAIN: `shanti/hipoteses-classes-20261223`

## Matemática aberta (elos do FINAL_ROOT)

| id | problema | estado | enunciado | falta |
|---|---|---|---|---|
| G.CLASSICO | GLOBAL | PROOF_REQUIRED | `MCore.Terminal.FINAL_ROOT_SETE_OS` | FINAL_ROOT_CLASSICAL: 0/7 wᵢ construídos |
| w_RH | RH | PROOF_REQUIRED | `ATK.EnunciadosOficiais.RH` | enunciado ATK.EnunciadosOficiais.RH |
| RH.1 | RH | PROOF_REQUIRED | `ATK.ObligationChains.RH_TN` | positividade total da Toeplitz dos aₙ de Ξ |
| RH.3 | RH | PROOF_REQUIRED | `ATK.ObligationChains.RH_CD3` | cD₃ ≥ 0 em toda janela; RH ⇒ RH.3 |
| RH.3k | RH | PROOF_REQUIRED | `ATK.JanelasOrdemK.RH_CDk` | enunciado ATK.JanelasOrdemK.RH_CDk |
| RH.4 | RH | PROOF_REQUIRED | `ATK.ObligationChains.RH_DInf` | D_∞ = 0 |
| RH.ULB | RH | PROOF_REQUIRED | `ATK.Conditional.Riemann.UniformLogBound` | cota logarítmica uniforme (alvo Λ_N = ln N · W_N limitado) |
| RH.c.pi01 | RH | PROOF_REQUIRED | `ATK.LogicaClassica.RH_Pi01` | frente B: RH é Π⁰₁ no kernel (Davis–Matiyasevich–Robinson na literatura) |
| w_PNP | PNP | PROOF_REQUIRED | `ATK.EnunciadosOficiais.PNP` | enunciado ATK.EnunciadosOficiais.PNP |
| PNP.1 | PNP | OPEN_MATH | `ATK.Conditional.PvsNP.SATNotInP` | SATNotInP modeloPNP SAT; equivalência com a ponte Cook–Levin do modelo |
| w_NS | NS | PROOF_REQUIRED | `ATK.EnunciadosOficiais.NS` | enunciado ATK.EnunciadosOficiais.NS |
| NS.1 | NS | PROOF_REQUIRED | `ATK.ObligationChains.NS_Desigualdade` | desigualdade diferencial da enstrofia; com dado pequeno fecha (ns_dado_pequeno), dados gra |
| NS.2 | NS | OPEN_MATH | `ATK.Conditional.NavierStokes.EnstrophyAPrioriBound` | dados grandes (O3): enunciado Lean mais próximo do rótulo NS.2 de elosAbertos |
| w_YM | YM | PROOF_REQUIRED | `ATK.YMOS.YM_OS` | YM na forma Osterwalder–Schrader (decisão do titular, 22/12/2026) |
| YM.0 | YM | PARAMETER_UNRESOLVED | `ATK.Conditional.YangMills.YMModel` | modelo L5 |
| YM.OS0 | YM | PROOF_REQUIRED | `ATK.YMOS.LimiteContinuo` | enunciado ATK.YMOS.LimiteContinuo |
| YM.OS1 | YM | PROOF_REQUIRED | `ATK.YMOS.OS1` | enunciado ATK.YMOS.OS1 |
| YM.OS2 | YM | PROOF_REQUIRED | `ATK.YMOS.OS2` | enunciado ATK.YMOS.OS2 |
| YM.OS3 | YM | PROOF_REQUIRED | `ATK.YMOS.OS3` | enunciado ATK.YMOS.OS3 |
| YM.NG | YM | PROOF_REQUIRED | `ATK.YMOS.NaoGaussiana` | enunciado ATK.YMOS.NaoGaussiana |
| YM.gap | YM | PROOF_REQUIRED | `ATK.YMOS.GapEuclidiano` | enunciado ATK.YMOS.GapEuclidiano |
| YM.ponte | YM | PROOF_REQUIRED | `ATK.ResiduoYM.OSConverse` | ponte OS → Wightman (YMNucleo) |
| w_BSD | BSD | PROOF_REQUIRED | `ATK.EnunciadosOficiais.BSD` | enunciado ATK.EnunciadosOficiais.BSD |
| BSD.1 | BSD | OPEN_MATH | `ATK.Conditional.BSD.RankOpen` | RankOpen / RefinedOpen |
| w_Hodge | Hodge | WITNESS_REQUIRED | `ATK.EnunciadosOficiais.Hodge` | depende de construções que a Mathlib não tem |
| Hodge.0 | Hodge | PARAMETER_UNRESOLVED | `ATK.Conditional.Hodge.HodgeModel` | modelo L3 |
| Hodge.C | Hodge | WITNESS_REQUIRED | `ATK.HodgeOficial.ConstrucoesHodge` | ponte esquema ↔ ideal, X(ℂ) subvariedade, de Rham, classe de ciclo |
| w_Beal | Beal | PROOF_REQUIRED | `ATK.EnunciadosOficiais.Beal` | enunciado ATK.EnunciadosOficiais.Beal |
| Beal.1 | Beal | PROOF_REQUIRED | `ATK.ObligationChains.Beal_Caixas` | todas as caixas |
| w_Beal.F1.2 | Beal | PROOF_REQUIRED | `ATK.SubelosBeal.bealFor_mdc_regular` | p ∣ mdc(x,y,z), p primo ímpar regular (inclui 23, 29, 31, 41, 43, 47, 53, 61, …) |

## Hipóteses nomeadas que faltam

| hipótese | problema | classe | estado | usos |
|---|---|---|---|---|
| `ATK.LigacaoBSD.Modularidade` | BSD | 2 | PROOF_REQUIRED | 8 |
| `FermatLastTheorem` | RH | 2 | VERIFIED_EXTERNAL | 5 |
| `ATK.FC.HasseWeil.HasseWeilQ` | BSD | 2 | PROOF_REQUIRED | 2 |
| `ATK.BealDarmonMerel.DarmonMerel` | Beal | 2 | PROOF_REQUIRED | 2 |
| `ATK.Conditional.BSD.GrossZagierKolyvagin` | BSD | 2 | PROOF_REQUIRED | 1 |
| `ATK.Conditional.BSD.RankOpen` | BSD | 3 | OPEN_MATH | 1 |
| `ATK.Conditional.BSD.RefinedOpen` | BSD | 3 | OPEN_MATH | 1 |
| `ATK.ConcreteTerminalCertificate.ConcreteFive` | GLOBAL | 3 | OPEN_MATH | 1 |
| `ATK.QuasiRiemann.QuasiRH` | RH | 2 | PROOF_REQUIRED | 1 |
| `ATK.ZeroClasses.PontesRH.PonteDeBruijnNewman` | RH | 2 | PROOF_REQUIRED | 1 |
| `ATK.ZeroClasses.PontesRH.PonteRodgersTao` | RH | 2 | PROOF_REQUIRED | 1 |
| `ATK.ZeroClasses.Forcar.Hext` | RH | 3 | OPEN_MATH | 1 |

## Contexto

- Lean: 3048 arquivos; no build 935; sorry/admit/axiom/native_decide no build: 0.
- Evidência de kernel: TSV com 15967 teoremas, proveniência do commit `52c294a79a`; 0 módulos do build sem proveniência e 0 com fonte mudada.
- Ramos do M-Core: 579 (578 contidos no main).
- PRs fechados sem merge: 26, todos com head no histórico do main.
- Workflows do M-Core: {'startup_failure': 27, 'success': 49, 'failure': 25, 'NUNCA_RODOU': 5, 'cancelled': 2}.
- Lean legado fora do build (conteúdo distinto), por diretório: Contaminated/NotImported: {'sorry': 1, 'axiom': 4}; MCore/V22: {'native_decide': 13}; atk-kernel/gate: {'sorry': 1}; audit/testes_portao: {'axiom': 2, 'sorry': 1, 'native_decide': 1}; kernelaudit/outros: {'axiom': 169, 'sorry': 80, 'admit': 1}; lean/MCore: {'axiom': 8}; recuperado/externos: {'axiom': 15}.
