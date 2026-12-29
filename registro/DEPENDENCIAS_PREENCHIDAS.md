# Dependências preenchidas do FINAL_ROOT

Gerado por `atk-kernel/mcnf/dependencias_preenchidas.py` em 2026-12-29. Nenhum estado mudou: nenhum produtor está sem hipóteses sobre o modelo designado.

| Id | Estado | Preenchimento | Produtor principal (arquivo, teorema) | Parâmetro que falta | Kernel |
|---|---|---|---|---|---|
| B2 | VERIFIED_EXTERNAL | PRODUTORES_CONDICIONAIS (1) | `atk-kernel/ATK/Exact.lean:230` `flt_of_beal` | `(h : Beal)` | COMPILADO |
| B5 | PROOF_REQUIRED | SEM_PECA | sem produtor no núcleo | `∀ (M : ATK.Conditional.Hodge.HodgeModel) (X : M.Variety), M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p), p ≤ 1 ∨ M.` | sem módulo |
| B6 | PROOF_REQUIRED | PRODUTORES_CONDICIONAIS (3) | `atk-kernel/ATK/Intersections/BSDCertifiedEdges.lean:56` `low_not_high` | `antecedente da implicação` | COMPILADO |
| B7 | PROOF_REQUIRED | SO_TESTEMUNHA_OU_VACUO (1) | `atk-kernel/ATK/F1YM.lean:40` `vale_no_vacuo` | `antecedente da implicação` | ACEITO_NO_FECHO_AUDITADO |
| B8 | PROOF_REQUIRED | PRODUTORES_CONDICIONAIS (1) | `atk-kernel/ATK/RotasOraculo.lean:69` `rota_B8` | `(h : (ATK.DarmonMerelReducao.DMSq 9 ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → ATK.DarmonMerelReducao.DMSq p) ∧ (ATK.DarmonMerelReduca` | SEM_REGISTRO_KERNEL |
| O1 | OPEN_MATH | PRODUTORES_CONDICIONAIS (4) | `atk-kernel/ATK/CapturaRH.lean:82` `captura_suficiente` | `{C : ℝ} (h : ∀ N : ℕ, Real.log (Real.log ((N : ℝ) + 2)) - C ≤ ∑ j ∈ range N, η j)` | COMPILADO |
| O1m | OPEN_MATH | PRODUTORES_CONDICIONAIS (17) | `atk-kernel/ATK/Conditional/Riemann.lean:57` `DN_tendsto_zero` | `(h : UniformLogBound)` | ACEITO_NO_FECHO_AUDITADO |
| O2 | OPEN_MATH | PRODUTORES_CONDICIONAIS (2) | `atk-kernel/ATK/UnifiedObligations.lean:136` `O2_lado_prova` | `(h : ∀ B, bealCaixa B)` | COMPILADO |
| O3 | OPEN_MATH | PRODUTORES_CONDICIONAIS (4) | `atk-kernel/ATK/AdaptiveRoutes.lean:55` `ns_split_bound` | `(M : NSModel) (h : ∀ u, M.Admissible u → ∀ T : ℝ, 0 < T → M.SmoothOn u T → ∃ B C : ℝ, (∀ t ∈ Set.Ico 0 T, t ≤ T/2 → M.en` | COMPILADO |
| O4 | OPEN_MATH | PRODUTORES_CONDICIONAIS (1) | `atk-kernel/ATK/RotasOraculo.lean:41` `rota_O4` | `(h : ATK.Conditional.PvsNP.PneNP ATK.ModeloPNP.modeloPNP)` | SEM_REGISTRO_KERNEL |
| O5 | OPEN_MATH | SEM_PECA | sem produtor no núcleo | `∀ (M : ATK.Conditional.Hodge.HodgeModel) (X : M.Variety), M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p), 2 ≤ p → p ` | sem módulo |
| O6 | OPEN_MATH | PRODUTORES_CONDICIONAIS (4) | `atk-kernel/ATK/Conditional/BSDResearchProgram.lean:40` `rankOpen_of_researchPrograms` | `{M : BSDModel.{u}} (P : ∀ E, 2 ≤ M.analyticRank E → BSDHigherRankProgram M E)` | COMPILADO |
| O7 | OPEN_MATH | PRODUTORES_CONDICIONAIS (1) | `atk-kernel/ATK/RotasOraculo.lean:52` `rota_O7` | `(h : ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ATK.BSDRefinada.FormulaRefinada E)` | SEM_REGISTRO_KERNEL |
| O8 | OPEN_MATH | PRODUTORES_CONDICIONAIS (4) | `atk-kernel/ATK/Conditional/YangMillsResearchProgram.lean:55` `constructiveYM4D_of_researchPrograms` | `{M : YMModel.{u, v, w}} (P : ∀ G, M.CompactSimple G → YM4DResearchProgram M G)` | COMPILADO |
| L3 | PARAMETER_UNRESOLVED | SEM_PECA | sem produtor no núcleo | `Nonempty ATK.Conditional.Hodge.HodgeModel` | sem módulo |
| L4 | PROOF_REQUIRED | SEM_PECA | sem produtor no núcleo | `sem folha registrada` | sem módulo |
| L5 | PARAMETER_UNRESOLVED | SEM_PECA | sem produtor no núcleo | `Nonempty ATK.Conditional.YangMills.YMModel` | sem módulo |
| B10 | PROOF_REQUIRED | SEM_PECA | sem produtor no núcleo | `Filter.Tendsto (fun T => ↑(ATK.BohrLandau.todos T).ncard / T) Filter.atTop Filter.atTop` | sem módulo |
| Mod | PROOF_REQUIRED | PRODUTORES_CONDICIONAIS (6) | `atk-kernel/ATK/BSDContinuationBound.lean:28` `modularidade_of_refined` | `(hO7 : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto)` | COMPILADO |

## O que falta para cada uma virar prova incondicional

| Id | Situação | Melhor produtor | Hipótese a descarregar | Falta |
|---|---|---|---|---|
| B2 | HIPOTESE_ABERTA | `atk-kernel/ATK/Exact.lean:230 flt_of_beal` | `Beal` | provar a hipótese do produtor (ou refutá-la) com prova interna aceita pelo kernel |
| B5 | SEM_ROTA | `nenhum` | `o próprio enunciado` | não existe no núcleo teorema que conclua o tipo; falta o próprio enunciado mínimo como prova |
| B6 | HIPOTESE_EQUIVALENTE_AO_PROBLEMA | `atk-kernel/ATK/RotasOraculo.lean:64 rota_B6` | `ATK.LigacaoBSD.ClayBSD` | a hipótese é equivalente à própria obrigação no núcleo: descarregá-la é provar o problema |
| B7 | SEM_ROTA | `nenhum` | `o próprio enunciado` | não existe no núcleo teorema que conclua o tipo; falta o próprio enunciado mínimo como prova |
| B8 | HIPOTESE_EQUIVALENTE_AO_PROBLEMA | `atk-kernel/ATK/RotasOraculo.lean:69 rota_B8` | `(ATK.DarmonMerelReducao.DMSq 9 ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → ATK.DarmonMerelReducao.DMSq p) ∧ (ATK.DarmonMerelR` | a hipótese é equivalente à própria obrigação no núcleo: descarregá-la é provar o problema |
| O1 | HIPOTESE_ABERTA | `atk-kernel/ATK/LogMajorantFinalProducer.lean:18 uniformBound` | `Certificate` | provar a hipótese do produtor (ou refutá-la) com prova interna aceita pelo kernel |
| O1m | HIPOTESE_EQUIVALENTE_AO_PROBLEMA | `atk-kernel/ATK/DescargaCondicionais.lean:139 necessidade_de_entradas` | `RiemannHypothesis` | a hipótese é equivalente à própria obrigação no núcleo: descarregá-la é provar o problema |
| O2 | HIPOTESE_ABERTA | `atk-kernel/ATK/UnifiedObligations.lean:136 O2_lado_prova` | `∀ B, bealCaixa B` | provar a hipótese do produtor (ou refutá-la) com prova interna aceita pelo kernel |
| O3 | HIPOTESE_ABERTA | `atk-kernel/ATK/Conditional/NavierStokesResearchProgram.lean:58 enstrophyAPrioriBound_of_researchPrograms` | `∀ u₀, M.Admissible u₀ → ∀ T : ℝ, 0 < T → M.SmoothOn u₀ T → EnstrophyControlProgram M u₀ T` | provar a hipótese do produtor (ou refutá-la) com prova interna aceita pelo kernel |
| O4 | HIPOTESE_EQUIVALENTE_AO_PROBLEMA | `atk-kernel/ATK/RotasOraculo.lean:41 rota_O4` | `ATK.Conditional.PvsNP.PneNP ATK.ModeloPNP.modeloPNP` | a hipótese é equivalente à própria obrigação no núcleo: descarregá-la é provar o problema |
| O5 | SEM_ROTA | `nenhum` | `o próprio enunciado` | não existe no núcleo teorema que conclua o tipo; falta o próprio enunciado mínimo como prova |
| O6 | HIPOTESE_ABERTA | `atk-kernel/ATK/Conditional/BSDResearchProgram.lean:40 rankOpen_of_researchPrograms` | `∀ E, 2 ≤ M.analyticRank E → BSDHigherRankProgram M E` | provar a hipótese do produtor (ou refutá-la) com prova interna aceita pelo kernel |
| O7 | HIPOTESE_ABERTA | `atk-kernel/ATK/RotasOraculo.lean:52 rota_O7` | `∀ E : WeierstrassCurve ℚ, E.IsElliptic → ATK.BSDRefinada.FormulaRefinada E` | provar a hipótese do produtor (ou refutá-la) com prova interna aceita pelo kernel |
| O8 | HIPOTESE_ABERTA | `atk-kernel/ATK/Conditional/YangMillsResearchProgram.lean:55 constructiveYM4D_of_researchPrograms` | `∀ G, M.CompactSimple G → YM4DResearchProgram M G` | provar a hipótese do produtor (ou refutá-la) com prova interna aceita pelo kernel |
| L3 | SEM_ROTA | `nenhum` | `o próprio enunciado` | não existe no núcleo teorema que conclua o tipo; falta o próprio enunciado mínimo como prova |
| L4 | SEM_ROTA | `nenhum` | `o próprio enunciado` | não existe no núcleo teorema que conclua o tipo; falta o próprio enunciado mínimo como prova |
| L5 | SEM_ROTA | `nenhum` | `o próprio enunciado` | não existe no núcleo teorema que conclua o tipo; falta o próprio enunciado mínimo como prova |
| B10 | SEM_ROTA | `nenhum` | `o próprio enunciado` | não existe no núcleo teorema que conclua o tipo; falta o próprio enunciado mínimo como prova |
| Mod | DEPENDE_DE_OUTRA_OBRIGACAO | `atk-kernel/ATK/Intersections/BSDCertifiedEdges.lean:13 modularity_edge` | `RefinedOpen actual` | descarregar antes O7 |

## Condições do índice

| Condição | Estado | Peça |
|---|---|---|
| complete | WITNESS_REQUIRED | SEM_PECA no núcleo |
| faithful | PARAMETER_UNRESOLVED | L3 e L5: só existem modelos vácuos ou triviais (ATK/ModelFidelity.lean, ATK/F1YM.lean); não servem como modelo genuíno. |
| provenance | VERIFICATION_REQUIRED | SEM_PECA no núcleo |
| empiricalValidation | WITNESS_REQUIRED | SEM_PECA no núcleo |
| covered | WITNESS_REQUIRED | ATK/FinalRootSpec.lean, final_root_real_nonempty_iff: o índice ⟨fun _ => True, fun _ _ => False⟩ cobre a única obrigação de SReal (Obligation := Unit); módulo COMPILADO. Para o índice de 26 nós do registro não há peça. |
| wellFounded_dependency | VERIFICATION_REQUIRED | ATK/FinalRootSpec.lean, final_root_real_nonempty_iff: WellFounded.intro para a relação vazia de SReal; módulo COMPILADO. A boa fundação do grafo de 26 nós do registro não está em Lean. |
| statement | OPEN_MATH | SEM_PECA no núcleo |
