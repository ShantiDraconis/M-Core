# Rotas do oráculo até o kernel

Gerado por `atk-kernel/mcnf/oraculo_rotas.py`. Cada rota compõe peças já aceitas pelo kernel e termina no único elo que falta. A composição está em `atk-kernel/ATK/RotasOraculo.lean` (`rota_X : elo → obrigação`, sem sorry nem axioma); kernel: COMPILADO. Composição aceita não fecha a obrigação: o elo continua aberto. Nenhum estado mudou.

| Id | Estado | Sequência (teoremas do núcleo) | Elo que falta | Classe do elo |
|---|---|---|---|---|
| B2 | VERIFIED_EXTERNAL | `flt_iff_irregulares` (ACEITO_NO_FECHO_AUDITADO) | `∀ p primo ≥ 23 irregular, FermatLastTheoremFor p` | RESULTADO_PUBLICADO: Wiles; no registro é VERIFIED_EXTERNAL e fica fora da prova interna |
| B5 | PROOF_REQUIRED | — | `∀ (M : ATK.Conditional.Hodge.HodgeModel) (X : M.Variety), M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p), p ≤ 1 ∨ M.` | RESULTADO_PUBLICADO: casos conhecidos de Hodge (Lefschetz (1,1) e dimensão complementar) a formalizar |
| B6 | PROOF_REQUIRED | `classical_rank_iff_directions` (COMPILADO) | `ATK.LigacaoBSD.ClayBSD` | EQUIVALENTE_AO_PROBLEMA: por esta rota o elo é o enunciado de posto de Clay; por outra, o teorema publicado de Gross–Zagier–Kolyvagin a formalizar |
| B7 | PROOF_REQUIRED | — | `∀ (M : ATK.Conditional.YangMills.YMModel) (G : M.Group) (μ : M.Euclidean), M.OSAxioms G μ → M.8 G (M.reconstruct μ) ; ∀ ` | RESULTADO_PUBLICADO: reconstrução de Osterwalder–Schrader a formalizar, sobre o modelo de L5 |
| B8 | PROOF_REQUIRED | `darmonMerel_iff_reduzido` (ACEITO_NO_FECHO_AUDITADO) | `(DMSq 9 ∧ ∀ p primo ≥ 5, DMSq p) ∧ (DMCube 4 ∧ ∀ p primo ≥ 5, DMCube p)` | RESULTADO_PUBLICADO: as famílias de Darmon–Merel (resultado publicado) a formalizar |
| O1 | OPEN_MATH | `inhabited_iff` (COMPILADO) | `Nonempty ATK.QuantitativeClosure.Parameter` | PARAMETRO: achar K com energy N ≤ K para todo N; equivale a O1 |
| O1m | OPEN_MATH | `inhabited_iff` (COMPILADO) → `DN_tendsto_zero` (ACEITO_NO_FECHO_AUDITADO) | `Nonempty ATK.QuantitativeClosure.Parameter` | PARAMETRO: o mesmo K de O1 (O1 implica O1m; O1m sozinho equivale a RH por rh_iff_DN) |
| O2 | OPEN_MATH | `O2_lado_prova` (COMPILADO) | `∀ B, ATK.UnifiedObligations.bealCaixa B` | EQUIVALENTE_AO_PROBLEMA: cada caixa B é decidível no kernel (LogicaClassica.caixaDec_iff); todas juntas são a conjectura de Beal |
| O3 | OPEN_MATH | `cota_de_clayA` (COMPILADO) | `ATK.PonteNS.EnstrofiaGlobal ∧ ClayStatementA modeloNS` | EQUIVALENTE_AO_PROBLEMA: a cota a priori sai do enunciado A de Clay para NS |
| O4 | OPEN_MATH | `pnp_separate_exact` (COMPILADO) | `ATK.Conditional.PvsNP.PneNP ATK.ModeloPNP.modeloPNP` | EQUIVALENTE_AO_PROBLEMA: PneNP do modelo genuíno é P ≠ NP |
| O5 | OPEN_MATH | — | `∀ (M : ATK.Conditional.Hodge.HodgeModel) (X : M.Variety), M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p), 2 ≤ p → p ` | EQUIVALENTE_AO_PROBLEMA: codimensão do meio de Hodge: é o núcleo aberto da conjectura |
| O6 | OPEN_MATH | `genuine_R05_directions` (COMPILADO) | `UpperRank modeloCompleto ∧ LowerRank modeloCompleto` | ABERTO: as duas desigualdades de posto para posto analítico ≥ 2 |
| O7 | OPEN_MATH | `refinedOpen_iff` (COMPILADO) | `∀ E : WeierstrassCurve ℚ, E.IsElliptic → ATK.BSDRefinada.FormulaRefinada E` | ABERTO: a fórmula refinada de BSD para toda curva elíptica sobre ℚ |
| O8 | OPEN_MATH | — | `∀ (M : ATK.Conditional.YangMills.YMModel) (G : M.Group), M.CompactSimple G → ∃ μ, M.OSAxioms G μ ∧ ∃ m, 0 < m ∧ M.Cluste` | EQUIVALENTE_AO_PROBLEMA: Yang–Mills 4D construtivo; depende antes do modelo genuíno de L5 |
| L3 | PARAMETER_UNRESOLVED | — | `Nonempty ATK.Conditional.Hodge.HodgeModel` | PARAMETRO: um HodgeModel genuíno (só há modelos vácuos em ModelFidelity) |
| L4 | PROOF_REQUIRED | — | `sem folha registrada` | ABERTO: fidelidade da parte do posto de modeloPosto; o motor não processou (tipo da obrigação não casa) |
| L5 | PARAMETER_UNRESOLVED | — | `Nonempty ATK.Conditional.YangMills.YMModel` | PARAMETRO: um YMModel genuíno (só há modelos vácuos em ModelFidelity e F1YM) |
| B10 | PROOF_REQUIRED | — | `Filter.Tendsto (fun T => ↑(ATK.BohrLandau.todos T).ncard / T) Filter.atTop Filter.atTop` | RESULTADO_PUBLICADO: N(T)/T → ∞ (Riemann–von Mangoldt) a formalizar |
| Mod | PROOF_REQUIRED | `refinedOpen_iff` (COMPILADO) → `modularidade_of_refined` (COMPILADO) | `∀ E : WeierstrassCurve ℚ, E.IsElliptic → ATK.BSDRefinada.FormulaRefinada E` | ABERTO: o elo de O7; por outro caminho, o teorema de modularidade publicado (modularidade_iff_continuation) |
