# Bloqueios da pesquisa — quantitativo (2026-12-26)

Base: main `324b2b3483`. Gerado por `scripts/bloqueios_varredura.py`; dados completos em `BLOQUEIOS_20261226.json`.

- **Total de bloqueios:** 371
- **Destravados nesta rodada:** 10
- **Restantes:** 361 (destraváveis sem matemática nova: 38; matemática aberta ou externa: 252)

## Por tipo (restantes)

| tipo | quantidade |
|---|---|
| PARAMETRO_OU_TERMO | 192 |
| ELO_FINAL_ROOT_ABERTO | 30 |
| WORKFLOW_STARTUP_FAILURE | 27 |
| RAMO_A_FRENTE_DO_MAIN | 26 |
| WORKFLOW_FAILURE | 25 |
| OBRIGACAO_REGISTRO | 18 |
| HIPOTESE_NOMEADA | 12 |
| INFRA | 9 |
| MODULO_FORA_DO_BUILD | 7 |
| PR_ABERTO | 7 |
| WORKFLOW_NUNCA_RODOU | 5 |
| WORKFLOW_CANCELLED | 2 |
| NULO_EM_REGISTRO | 1 |

## Por classe operacional (restantes)

| classe | quantidade | o que é |
|---|---|---|
| MATEMATICA_ABERTA_OU_EXTERNA | 255 | exige matemática nova ou formalização que não está na Mathlib; vai ao motor de formalização |
| CI_GITHUB_ACTIONS | 59 | workflow do GitHub Actions; com BL-001 (startup_failure em todo workflow) nenhum job roda; a compilação e a auditoria seguem no Railway (atk-kernel-gate, mcore-lean-audit) |
| REPOSITORIO_SEM_MATEMATICA | 40 | arquivos, registro ou build do próprio repositório; destravável sem matemática nova |
| INTENCIONAL_NAO_MESCLAR | 3 | o próprio item pede para não mesclar; não é bloqueio do fluxo |
| CONTA_DO_TITULAR | 2 | só o dono da conta destrava (GitHub Actions, credenciais, tokens) |
| AMBIENTE_CONTORNADO | 1 | limite do ambiente das sessões, contornado pelo Railway |
| COORDENACAO_ENTRE_SESSOES | 1 | recurso compartilhado entre sessões; não trava o kernel |

## Por problema (restantes)

| problema | quantidade |
|---|---|
| GLOBAL | 107 |
| RH | 45 |
| YM | 40 |
| BSD | 40 |
| Hodge | 34 |
| NS | 31 |
| PNP | 30 |
| Poincare | 28 |
| Beal | 6 |

## Destravados nesta rodada

- OBRIGACAO_REGISTRO: `MW`
- REGISTRO_DIVERGENTE: `GLOBAL_STATE/MW`
- MODULO_FORA_DO_BUILD: `atk-kernel/ATK/ClosedMathRotas.lean`
- IMPORT_CICLO: `ATK.DInfinito -> ATK.ZeroClasses.LittlewoodMu -> ATK.ZeroClasses.PerronDirichlet (… 43 módulos)`
- IMPORT_CICLO: `ATK.DInfinito -> ATK.ZeroClasses.LittlewoodMu -> ATK.ZeroClasses.PerronDirichlet (… 43 módulos)`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDContinuationBound.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDPortoes.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/BSDRefinada.lean`
- EVIDENCIA_KERNEL_DESATUALIZADA: `atk-kernel/ATK/DInfinito.lean`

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

- Lean: 3118 arquivos; no build 938; sorry/admit/axiom/native_decide no build: 0.
- Evidência de kernel: TSV com 16007 teoremas, proveniência do commit `3abd26bc1b`; 0 módulos do build sem proveniência e 0 com fonte mudada.
- Ramos do M-Core: 628 (602 contidos no main).
- PRs fechados sem merge: 26, todos com head no histórico do main.
- Workflows do M-Core: {'startup_failure': 27, 'success': 49, 'failure': 25, 'NUNCA_RODOU': 5, 'cancelled': 2}.
- Lean legado fora do build (conteúdo distinto), por diretório: Contaminated/NotImported: {'sorry': 1, 'axiom': 4}; MCore/V22: {'native_decide': 13}; atk-kernel/gate: {'sorry': 1}; audit/testes_portao: {'axiom': 2, 'sorry': 1, 'native_decide': 1}; kernelaudit/outros: {'axiom': 169, 'sorry': 80, 'admit': 1}; lean/MCore: {'axiom': 8}; recuperado/externos: {'axiom': 15}.
