# Dependências preenchidas do FINAL_ROOT

Gerado por `atk-kernel/mcnf/dependencias_preenchidas.py` em 2026-12-28. Nenhum estado mudou: nenhum produtor está sem hipóteses sobre o modelo designado.

| Id | Estado | Preenchimento | Produtor principal (arquivo, teorema) | Parâmetro que falta | Kernel |
|---|---|---|---|---|---|
| B2 | VERIFIED_EXTERNAL | PRODUTORES_CONDICIONAIS (1) | `atk-kernel/ATK/Exact.lean:230` `flt_of_beal` | `(h : Beal)` | COMPILADO |
| B5 | PROOF_REQUIRED | SEM_PECA | sem produtor no núcleo | `∀ (M : ATK.Conditional.Hodge.HodgeModel) (X : M.Variety), M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p), p ≤ 1 ∨ M.` | sem módulo |
| B6 | PROOF_REQUIRED | SO_TESTEMUNHA_OU_VACUO (2) | `atk-kernel/ATK/Intersections/BSDCertifiedEdges.lean:56` `low_not_high` | `antecedente da implicação` | COMPILADO |
| B7 | PROOF_REQUIRED | SO_TESTEMUNHA_OU_VACUO (1) | `atk-kernel/ATK/F1YM.lean:40` `vale_no_vacuo` | `antecedente da implicação` | ACEITO_NO_FECHO_AUDITADO |
| B8 | PROOF_REQUIRED | SEM_PECA | sem produtor no núcleo | `∀ (n A B C : ℕ), 4 ≤ n → 0 < A → 0 < B → A.Coprime B → A ^ n + B ^ n ≠ C ^ 2; ∀ (n A B C : ℕ), 3 ≤ n → 0 < A → 0 < B → A` | sem módulo |
| O1 | OPEN_MATH | PRODUTORES_CONDICIONAIS (4) | `atk-kernel/ATK/CapturaRH.lean:82` `captura_suficiente` | `{C : ℝ} (h : ∀ N : ℕ, Real.log (Real.log ((N : ℝ) + 2)) - C ≤ ∑ j ∈ range N, η j)` | COMPILADO |
| O1m | OPEN_MATH | PRODUTORES_CONDICIONAIS (20) | `atk-kernel/ATK/Conditional/Riemann.lean:57` `DN_tendsto_zero` | `(h : UniformLogBound)` | ACEITO_NO_FECHO_AUDITADO |
| O2 | OPEN_MATH | PRODUTORES_CONDICIONAIS (1) | `atk-kernel/ATK/UnifiedObligations.lean:136` `O2_lado_prova` | `(h : ∀ B, bealCaixa B)` | COMPILADO |
| O3 | OPEN_MATH | PRODUTORES_CONDICIONAIS (4) | `atk-kernel/ATK/AdaptiveRoutes.lean:55` `ns_split_bound` | `(M : NSModel) (h : ∀ u, M.Admissible u → ∀ T : ℝ, 0 < T → M.SmoothOn u T → ∃ B C : ℝ, (∀ t ∈ Set.Ico 0 T, t ≤ T/2 → M.en` | COMPILADO |
| O4 | OPEN_MATH | SEM_PECA | sem produtor no núcleo | `∀ (M : ATK.Conditional.PvsNP.ComplexityModel) (SAT : M.Lang), SAT ∉ M.P` | sem módulo |
| O5 | OPEN_MATH | SEM_PECA | sem produtor no núcleo | `∀ (M : ATK.Conditional.Hodge.HodgeModel) (X : M.Variety), M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p), 2 ≤ p → p ` | sem módulo |
| O6 | OPEN_MATH | PRODUTORES_CONDICIONAIS (3) | `atk-kernel/ATK/Conditional/BSDResearchProgram.lean:40` `rankOpen_of_researchPrograms` | `{M : BSDModel.{u}} (P : ∀ E, 2 ≤ M.analyticRank E → BSDHigherRankProgram M E)` | COMPILADO |
| O7 | OPEN_MATH | SEM_PECA | sem produtor no núcleo | `∀ (M : ATK.Conditional.BSD.BSDModel) (E : M.Curve), M.4 E` | sem módulo |
| O8 | OPEN_MATH | PRODUTORES_CONDICIONAIS (4) | `atk-kernel/ATK/Conditional/YangMillsResearchProgram.lean:55` `constructiveYM4D_of_researchPrograms` | `{M : YMModel.{u, v, w}} (P : ∀ G, M.CompactSimple G → YM4DResearchProgram M G)` | COMPILADO |
| L3 | PARAMETER_UNRESOLVED | SEM_PECA | sem produtor no núcleo | `Nonempty ATK.Conditional.Hodge.HodgeModel` | sem módulo |
| L4 | PROOF_REQUIRED | SEM_PECA | sem produtor no núcleo | `sem folha registrada` | sem módulo |
| L5 | PARAMETER_UNRESOLVED | SEM_PECA | sem produtor no núcleo | `Nonempty ATK.Conditional.YangMills.YMModel` | sem módulo |
| B10 | PROOF_REQUIRED | SEM_PECA | sem produtor no núcleo | `Filter.Tendsto (fun T => ↑(ATK.BohrLandau.todos T).ncard / T) Filter.atTop Filter.atTop` | sem módulo |
| Mod | PROOF_REQUIRED | PRODUTORES_CONDICIONAIS (5) | `atk-kernel/ATK/BSDContinuationBound.lean:28` `modularidade_of_refined` | `(hO7 : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto)` | COMPILADO |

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
