# Bloqueios da pesquisa — quantitativo (2026-12-23)

Base: main `307d9cb4fa`. Gerado por `scripts/bloqueios_varredura.py`; dados completos em `BLOQUEIOS_20261223.json`.

- **Total de bloqueios:** 760
- **Destravados nesta rodada:** 3
- **Restantes:** 757 (destraváveis sem matemática nova: 424; matemática aberta ou externa: 259)

## Por tipo (restantes)

| tipo | quantidade |
|---|---|
| EVIDENCIA_KERNEL_DESATUALIZADA | 386 |
| PARAMETRO_OU_TERMO | 192 |
| MODULO_FORA_DO_BUILD | 32 |
| ELO_FINAL_ROOT_ABERTO | 30 |
| WORKFLOW_STARTUP_FAILURE | 27 |
| OBRIGACAO_REGISTRO | 25 |
| WORKFLOW_FAILURE | 25 |
| HIPOTESE_NOMEADA | 12 |
| INFRA | 12 |
| WORKFLOW_NUNCA_RODOU | 5 |
| DELTA_KERNEL_PENDENTE | 3 |
| PR_ABERTO | 3 |
| REGISTRO_DIVERGENTE | 2 |
| WORKFLOW_CANCELLED | 2 |
| RAMO_A_FRENTE_DO_MAIN | 1 |

## Por problema (restantes)

| problema | quantidade |
|---|---|
| GLOBAL | 313 |
| RH | 103 |
| BSD | 76 |
| NS | 71 |
| Hodge | 52 |
| PNP | 48 |
| YM | 46 |
| Poincare | 28 |
| Beal | 20 |

## Destravados nesta rodada

- REGISTRO_DESATUALIZADO: `atk-kernel/FINAL_ROOT/dependencies/conditional-158-delta.json`
- NULO_EM_REGISTRO: `atk-kernel/FINAL_ROOT/dependencies/asymptotic-calculation-tree.json`
- PR_ABERTO: `M-Core#297`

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

- Lean: 3047 arquivos; no build 903; sorry/admit/axiom/native_decide no build: 0.
- Evidência de kernel: TSV com 7135 teoremas, proveniência do commit `e69ee84b9b`; 374 módulos do build sem proveniência e 12 com fonte mudada.
- Ramos do M-Core: 577 (576 contidos no main).
- PRs fechados sem merge: 26, todos com head no histórico do main.
- Workflows do M-Core: {'startup_failure': 27, 'success': 49, 'failure': 25, 'NUNCA_RODOU': 5, 'cancelled': 2}.
- Lean legado fora do build (conteúdo distinto), por diretório: Contaminated/NotImported: {'sorry': 1, 'axiom': 4}; MCore/V22: {'native_decide': 13}; atk-kernel/gate: {'sorry': 1}; audit/testes_portao: {'axiom': 2, 'sorry': 1, 'native_decide': 1}; kernelaudit/outros: {'axiom': 169, 'sorry': 80, 'admit': 1}; lean/MCore: {'axiom': 8}; recuperado/externos: {'axiom': 15}.
