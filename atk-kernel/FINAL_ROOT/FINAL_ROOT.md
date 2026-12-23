# FINAL_ROOT

Pacote gerado de `FINAL_ROOT.lean` (fonte canônica) por `gerador/gen_final_root.py`. O Lean é a autoridade; `FINAL_ROOT.json` é o índice universal; os demais formatos derivam dele.

- Commit das fontes: `e0158e9426b8c4417a347e77833473fcfb96a380`
- Lean: 4.35.0 (leanprover/lean4:v4.35.0), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **FINAL_ROOT_CLASSICAL: 0/7** (`MCore.Terminal.nenhuma_fechada`)
- FINAL_ROOT_MATH: habitante `CLOSED_FDE` nas linhas RH e Beal (`ATK.FDEClosure.closedFDE_RH_Beal`), que não decide os enunciados (`ATK.FDEClosure.closed_fde_nao_decide`).
- Registro: 169 elos, 198 declarações auditadas na elaboração, 0 axioma fora de `propext`, `Classical.choice`, `Quot.sound`.

## Estado das sete obrigações terminais

| wᵢ | estado | elos abertos no fecho | subelos abertos sem nome Lean | falta (registro do kernel) |
|---|---|---|---|---|
| w_RH | PROOF_REQUIRED | RH.1, RH.4, RH.ULB | 12 | prova de RiemannHypothesis ou zero fora da linha; RH.1 TN; RH.2 provado com gênero (XiCresc.tn_de_rh; sem gênero refutado); RH.3 só ordem 3 refutado; RH.4 finito refutado |
| w_PNP | PROOF_REQUIRED | PNP.1 | 2 | separação classeP ≠ classeNP ou igualdade |
| w_NS | PROOF_REQUIRED | NS.1, NS.2 | 3 | enunciado (A) do Clay; ¬(A) é (C); (B)/(D) periódicos fora deste alvo |
| w_YM | PROOF_REQUIRED | YM.NG, YM.OS0, YM.OS1, YM.OS2, YM.OS3, YM.gap, YM.ponte | 1 | YM_OS: limite contínuo de Wilson, OS0–OS3, não gaussiana, lacuna euclidiana Δ > 0; ponte OS → Wightman (YMNucleo) PROOF_REQUIRED |
| w_BSD | PROOF_REQUIRED | BSD.1 | 3 | posto (Clay) e fórmula refinada |
| w_Hodge | WITNESS_REQUIRED | Hodge.0, Hodge.C | 3 | X(ℂ) a partir do ideal: compacto, Hausdorff (HodgeAnalitico); ℙᴺ(ℂ) variedade complexa (HodgeCartas); falta ponte esquema ↔ ideal e X(ℂ) como subvariedade complexa; de Rham e decomposição de Hodge; classe de ciclo |
| w_Beal | PROOF_REQUIRED | Beal.1 | 3 | lei uniforme fechada para 3 ∣ mdc ou 4 ∣ mdc dos expoentes (BealUniforme); caixa 10 no kernel; falta o resto dos expoentes ou contraexemplo |

## O que falta (curto, para colar em outra ferramenta)

- **G.CLASSICO** `MCore.Terminal.FINAL_ROOT_SETE_OS` [PROOF_REQUIRED]: `ATK.HodgeOficial.ConstrucoesHodge → Type := fun C => MCore.Terminal.FINAL_ROOT_CLASSICAL (MCore.Terminal.seteEnunciadosOS C)`
- **w_RH** `ATK.EnunciadosOficiais.RH` [PROOF_REQUIRED]: `Prop := RiemannHypothesis`
- **RH.1** `ATK.ObligationChains.RH_TN` [PROOF_REQUIRED]: `Prop := (ATK.ToeplitzTN.toep ATK.XiTP.aXi).IsTotallyNonneg`
- **RH.3** `ATK.ObligationChains.RH_CD3` [PROOF_REQUIRED]: `Prop := ∀ (n : ℕ), 0 ≤ (ATK.ObligationChains.janela n).det`
- **RH.3k** `ATK.JanelasOrdemK.RH_CDk` [PROOF_REQUIRED]: `ℕ → Prop := fun k => ∀ (n : ℕ), 0 ≤ (ATK.JanelasOrdemK.janelaK k n).det`
- **RH.4** `ATK.ObligationChains.RH_DInf` [PROOF_REQUIRED]: `Prop := ⨅ N, ATK.Conditional.Riemann.DN N = 0`
- **RH.ULB** `ATK.Conditional.Riemann.UniformLogBound` [PROOF_REQUIRED]: `Prop := ∃ K, ∀ (N : ℕ), ATK.Conditional.Riemann.DN N ≤ K / Real.log (↑N + 2)`
- **RH.c.pi01** `ATK.LogicaClassica.RH_Pi01` [PROOF_REQUIRED]: `Prop := ATK.LogicaClassica.Pi01 RiemannHypothesis`
- **w_PNP** `ATK.EnunciadosOficiais.PNP` [PROOF_REQUIRED]: `Prop := ATK.LigacaoPNP.PneNP`
- **PNP.1** `ATK.Conditional.PvsNP.SATNotInP` [OPEN_MATH]: `(M : ATK.Conditional.PvsNP.ComplexityModel) → M.Lang → Prop := fun M SAT => SAT ∉ M.P`
- **w_NS** `ATK.EnunciadosOficiais.NS` [PROOF_REQUIRED]: `Prop := ATK.ClosedMathReal.NSReal`
- **NS.1** `ATK.ObligationChains.NS_Desigualdade` [PROOF_REQUIRED]: `ATK.Conditional.NavierStokes.NSModel → Prop := fun M => ∃ a b, 0 < a ∧ 0 < b ∧ ∀ (d : M.Data), M.Admissible d → ∃ y', (∀ (t : ℝ), HasDerivAt (M.enstrophy d) (y' t) t) ∧ ∀ (t : ℝ), 0 ≤ t → y' t ≤ -a * M.enstrophy d t + b * M.enstrophy d t ^ 3`
- **NS.2** `ATK.Conditional.NavierStokes.EnstrophyAPrioriBound` [OPEN_MATH]: `ATK.Conditional.NavierStokes.NSModel → Prop := fun M => ∀ (u₀ : M.Data), M.Admissible u₀ → ∀ (T : ℝ), 0 < T → M.SmoothOn u₀ T → ∃ B, ∀ t ∈ Set.Ico 0 T, M.enstrophy u₀ t ≤ B`
- **w_YM** `ATK.YMOS.YM_OS` [PROOF_REQUIRED]: `Prop := ∀ (N : ℕ) (G : Subgroup ↥(ATK.YMOS.UN N)), ATK.YMOS.CompactoSimples G → ∀ (μ : MeasureTheory.Measure ↥G), MeasureTheory.IsProbabilityMeasure μ → μ.IsMulLeftInvariant → ∃ W, ATK.YMOS.LimiteContinuo μ W ∧ ATK.YMOS.OS1 W ∧ ATK.YMOS.OS2 W ∧ ATK.YMOS.OS3 W ∧ ATK.YMOS.NaoGaussiana W ∧ ∃ Δ, 0 < Δ ∧ ATK.YMOS.GapEuclidiano W Δ`
- **YM.OS0** `ATK.YMOS.LimiteContinuo` [PROOF_REQUIRED]: `{N : ℕ} → {G : Subgroup ↥(ATK.YMOS.UN N)} → MeasureTheory.Measure ↥G → ATK.YMOS.Schwinger → Prop := fun {N} {G} μ W => ∃ a β Z L, (∀ (j : ℕ), 0 < a j) ∧ Filter.Tendsto a Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun j => a j * (↑(L j) + 1)) Filter.atTop Filter.atTop ∧ ∀ (n : ℕ) (f : ATK.YMOS.Teste n), Filter.Tendsto (fun j => ATK.YMOS.schwingerRede μ (L j) (a j) (β j) (Z j) n f) Filter.atTop (nhds (`
- **YM.OS1** `ATK.YMOS.OS1` [PROOF_REQUIRED]: `ATK.YMOS.Schwinger → Prop := fun W => ∀ (n : ℕ) (f g : ATK.YMOS.Teste n) (R : ATK.YMOS.EE ≃ₗᵢ[ℝ] ATK.YMOS.EE) (b : ATK.YMOS.EE), (∀ (x : ATK.YMOS.Conf n), g x = f fun i => R (x i) + b) → (W.S n) g = (W.S n) f`
- **YM.OS2** `ATK.YMOS.OS2` [PROOF_REQUIRED]: `ATK.YMOS.Schwinger → Prop := fun W => ∀ (m : ℕ) (k : Fin m → ℕ) (f : (j : Fin m) → ATK.YMOS.Teste (k j)), (∀ (j : Fin m), ATK.YMOS.TempoPositivo (f j)) → ∀ (c : Fin m → ℝ) (h : (i j : Fin m) → ATK.YMOS.Teste (k i + k j)), (∀ (i j : Fin m) (x : ATK.YMOS.Conf (k i + k j)), (h i j) x = ((f i) fun a => ATK.YMOS.theta (x (Fin.castAdd (k j) a))) * (f j) fun b => x (Fin.natAdd (k i) b)) → 0 ≤ ∑ i, ∑ j, c`
- **YM.OS3** `ATK.YMOS.OS3` [PROOF_REQUIRED]: `ATK.YMOS.Schwinger → Prop := fun W => ∀ (n : ℕ) (f g : ATK.YMOS.Teste n) (σ : Equiv.Perm (Fin n)), (∀ (x : ATK.YMOS.Conf n), g x = f (x ∘ ⇑σ)) → (W.S n) g = (W.S n) f`
- **YM.NG** `ATK.YMOS.NaoGaussiana` [PROOF_REQUIRED]: `ATK.YMOS.Schwinger → Prop := fun W => ∃ f M, ATK.YMOS.Momentos W f M ∧ ∃ n, 3 ≤ n ∧ ATK.YMOS.cumulante M n ≠ 0`
- **YM.gap** `ATK.YMOS.GapEuclidiano` [PROOF_REQUIRED]: `ATK.YMOS.Schwinger → ℝ → Prop := fun W Δ => ∀ (k l : ℕ) (f : ATK.YMOS.Teste k) (g : ATK.YMOS.Teste l), ∃ C, ∀ (t : ℝ), 0 ≤ t → ∀ (h : ATK.YMOS.Teste (k + l)), (∀ (x : ATK.YMOS.Conf (k + l)), h x = (f fun a => x (Fin.castAdd l a)) * g fun b => ATK.YMOS.tempo (-t) (x (Fin.natAdd k b))) → |(W.S (k + l)) h - (W.S k) f * (W.S l) g| ≤ C * Real.exp (-Δ * t)`
- **YM.ponte** `ATK.ResiduoYM.OSConverse` [PROOF_REQUIRED]: `ATK.Conditional.YangMills.YMModel → Prop := fun M => ∀ (G : M.Group) (T : M.Quantum), M.IsQuantumYM G T → ∀ (Δ : ℝ), 0 < Δ → M.GapAtLeast T Δ → ∃ μ, M.OSAxioms G μ ∧ M.ClusterRate μ Δ`
- **w_BSD** `ATK.EnunciadosOficiais.BSD` [PROOF_REQUIRED]: `Prop := ATK.BSDRefinada.ClayBSDCompleto`
- **BSD.1** `ATK.Conditional.BSD.RankOpen` [OPEN_MATH]: `ATK.Conditional.BSD.BSDModel → Prop := fun M => ∀ (E : M.Curve), 2 ≤ M.analyticRank E → M.rank E = M.analyticRank E`
- **w_Hodge** `ATK.EnunciadosOficiais.Hodge` [WITNESS_REQUIRED]: `ATK.HodgeOficial.ConstrucoesHodge → Prop := fun C => ATK.HodgeOficial.HodgeOficial C`
- **w_Beal** `ATK.EnunciadosOficiais.Beal` [PROOF_REQUIRED]: `Prop := ATK.Conditional.Beal.BealConjecture`
- **Beal.1** `ATK.ObligationChains.Beal_Caixas` [PROOF_REQUIRED]: `Prop := ∀ (B : ℕ), ATK.UnifiedObligations.bealCaixa B`
- **Beal.ext.FLT** `FermatLastTheorem` [VERIFIED_EXTERNAL]: `Prop := ∀ n ≥ 3, FermatLastTheoremFor n`

Uma proposta externa (por exemplo, colada de outro assistente) entra neste pacote só depois de compilada no kernel ou conferida contra o código, com a origem registrada em `FINAL_ROOT.provenance.json`.

## Núcleo terminal

| id | papel | declaração | estado | relação com Pᵢ | depende | origem |
|---|---|---|---|---|---|---|
| G.V2 | definicao | [`ATK.FinalRootSpec.FINAL_ROOT`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FinalRootSpec.lean#L60) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| G.exato | equivalencia | [`ATK.FinalRootSpec.final_root_nonempty_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FinalRootSpec.lean#L121) | VERIFIED | NAO_APLICAVEL | G.V2 | #292 `e0158e94` |
| G.exato_real | equivalencia | [`ATK.FinalRootSpec.final_root_real_nonempty_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FinalRootSpec.lean#L159) | VERIFIED | NAO_APLICAVEL | G.V2 | #292 `e0158e94` |
| G.produtores | reducao | [`ATK.FinalRootSpec.produtores_de_final_root`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FinalRootSpec.lean#L105) | VERIFIED | NAO_APLICAVEL | G.V2 | #292 `e0158e94` |
| G.raiz | reducao | [`ATK.FinalRoot.raiz_de_produtores`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FinalRoot.lean#L81) | VERIFIED | NAO_APLICAVEL | G.produtores | #292 `e0158e94` |
| G.CLASSICO | terminal | [`MCore.Terminal.FINAL_ROOT_SETE_OS`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/TerminalObligationAudit.lean#L56) | PROOF_REQUIRED | NAO_APLICAVEL | w_RH, w_PNP, w_NS, w_YM, w_BSD, w_Hodge, w_Beal | #292 `e0158e94` |
| G.classico_trivial | prova | [`MCore.Terminal.final_root_sete_classico`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/TerminalObligationAudit.lean#L99) | VERIFIED | NAO_APLICAVEL | G.CLASSICO | #292 `e0158e94` |
| G.MATH | definicao | [`ATK.Coexistence.FINAL_ROOT_MATH`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Coexistence.lean#L176) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| G.math_para_classico | reducao | [`ATK.Coexistence.math_to_classical`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Coexistence.lean#L187) | VERIFIED | NAO_APLICAVEL | G.MATH, G.CLASSICO | #292 `e0158e94` |
| G.math_residuos | prova | [`ATK.Coexistence.final_root_math_residuos`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Coexistence.lean#L179) | VERIFIED | NAO_APLICAVEL | G.MATH | #292 `e0158e94` |
| G.FDE | definicao | [`ATK.FDEClosure.CLOSED_FDE`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FDEClosure.lean#L34) | VERIFIED | NAO_APLICAVEL | G.MATH | #292 `e0158e94` |
| G.FDE_RH_Beal | habitante | [`ATK.FDEClosure.closedFDE_RH_Beal`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FDEClosure.lean#L40) | CLOSED_FDE | NAO_APLICAVEL | G.FDE | #292 `e0158e94` |
| G.fde_nao_decide | prova | [`ATK.FDEClosure.closed_fde_nao_decide`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FDEClosure.lean#L55) | VERIFIED | NAO_APLICAVEL | G.FDE | #292 `e0158e94` |
| G.convergente_nao_fecha | prova | [`ATK.ConvergenceLedger.converging_never_closes`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ConvergenceLedger.lean#L159) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| G.sem_elo_mais_fraco | prova | [`ATK.MapaLacunas.sem_elo_estritamente_mais_fraco`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/MapaLacunas.lean#L33) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| G.elo_residual | equivalencia | [`ATK.MapaLacunas.elo_residual_equivalente`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/MapaLacunas.lean#L29) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| G.conflito | prova | [`ATK.ConflictResolution.conflict_theorem`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ConflictResolution.lean#L5) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| G.contexto_residual | prova | [`ATK.ConflictResolution.shared_context_residual`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ConflictResolution.lean#L18) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| G.cauda | prova | [`ATK.TruncamentoCauda.estrita_nao_passa_ao_limite`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/TruncamentoCauda.lean#L88) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| G.testemunha_condicional | reducao | [`ATK.ObligationChains.testemunhaFinalRoot`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L150) | VERIFIED | NAO_APLICAVEL | RH.1, Beal.1 | #292 `e0158e94` |

## Hipótese de Riemann

| id | papel | declaração | estado | relação com Pᵢ | depende | origem |
|---|---|---|---|---|---|---|
| w_RH | terminal | [`ATK.EnunciadosOficiais.RH`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EnunciadosOficiais.lean#L26) | PROOF_REQUIRED | NAO_APLICAVEL | RH.1, RH.4, RH.ULB, w_RH.F1, w_RH.F2, w_RH.F3, w_RH.F4, w_RH.F5, w_RH.F6, w_RH.F7, w_RH.F8 | #292 `e0158e94` |
| RH.1 | elo_aberto | [`ATK.ObligationChains.RH_TN`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L32) | PROOF_REQUIRED | EQUIVALENTE | — | #292 `e0158e94` |
| RH.2 | descarga | [`ATK.ObligationChains.RH_Edrei`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L36) | CLOSED_MATH | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.3 | elo_aberto | [`ATK.ObligationChains.RH_CD3`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L81) | PROOF_REQUIRED | MAIS_FRACO_OU_IGUAL | RH.1 | #292 `e0158e94` |
| RH.3k | elo_aberto | [`ATK.JanelasOrdemK.RH_CDk`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/JanelasOrdemK.lean#L50) | PROOF_REQUIRED | MAIS_FRACO_OU_IGUAL | RH.1 | #292 `e0158e94` |
| RH.4 | elo_aberto | [`ATK.ObligationChains.RH_DInf`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L92) | PROOF_REQUIRED | EQUIVALENTE | — | #292 `e0158e94` |
| RH.ULB | elo_aberto | [`ATK.Conditional.Riemann.UniformLogBound`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Conditional/Riemann.lean#L52) | PROOF_REQUIRED | MAIS_FORTE_OU_IGUAL | — | #292 `e0158e94` |
| RH.c.rh_iff_tn | equivalencia | [`ATK.MapaLacunas.rh_iff_tn`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/MapaLacunas.lean#L44) | VERIFIED | NAO_APLICAVEL | RH.1, RH.2 | #292 `e0158e94` |
| RH.c.rh_de_tn | reducao | [`ATK.ObligationChains.rh_de_tn`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L41) | VERIFIED | NAO_APLICAVEL | RH.1 | #292 `e0158e94` |
| RH.c.tn_janela | reducao | [`ATK.ObligationChains.tn_janela`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L70) | VERIFIED | NAO_APLICAVEL | RH.1 | #292 `e0158e94` |
| RH.c.tn_cd3 | reducao | [`ATK.ObligationChains.tn_cd3`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L74) | VERIFIED | NAO_APLICAVEL | RH.1, RH.3 | #292 `e0158e94` |
| RH.c.rh_de_dinf | reducao | [`ATK.ObligationChains.rh_de_dinf`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L95) | VERIFIED | NAO_APLICAVEL | RH.4 | #292 `e0158e94` |
| RH.c.dinf_iff_tn | equivalencia | [`ATK.MapaLacunas.dinf_iff_tn`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/MapaLacunas.lean#L72) | VERIFIED | NAO_APLICAVEL | RH.4, RH.1, RH.2 | #292 `e0158e94` |
| RH.c.nao_rh_de_menor | criterio_refutacao | [`ATK.MapaLacunas.nao_rh_de_menor`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/MapaLacunas.lean#L48) | VERIFIED | NAO_APLICAVEL | RH.2 | #292 `e0158e94` |
| RH.c.nao_rh_de_janela | criterio_refutacao | [`ATK.MapaLacunas.nao_rh_de_janela`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/MapaLacunas.lean#L54) | VERIFIED | NAO_APLICAVEL | RH.2 | #292 `e0158e94` |
| RH.c.nao_rh_de_janelaK | criterio_refutacao | [`ATK.MapaLacunas.nao_rh_de_janelaK`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/MapaLacunas.lean#L59) | VERIFIED | NAO_APLICAVEL | RH.2 | #292 `e0158e94` |
| RH.c.rh_iff_genero0 | equivalencia | [`ATK.XiCresc.rh_iff_genero0`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/XiCrescimento.lean#L349) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.rh_iff_menores | equivalencia | [`ATK.XiCresc.rh_iff_menores`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/XiCrescimento.lean#L340) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.hadamard_tn | prova | [`ATK.Hadamard.hadamard_tn`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/HadamardGenero0.lean#L927) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.edrei_inteira | prova | [`ATK.Edrei.edrei_inteira`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EdreiInteira.lean#L545) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.vazio | equivalencia | [`ATK.ForaDaLinha.riemann_iff_vazio`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ForaDaLinha.lean#L36) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.circulo | equivalencia | [`ATK.EsferaInversao.rh_iff_circulo`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EsferaInversao.lean#L122) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.disco | equivalencia | [`ATK.EsferaInversao.naoRH_iff_disco`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EsferaInversao.lean#L136) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.truncados | equivalencia | [`ATK.ZerosTruncados.naoRH_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ZerosTruncados.lean#L145) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.DN | equivalencia | [`ATK.NecessidadeRH.rh_iff_DN`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/NecessidadeRH.lean#L395) | VERIFIED | NAO_APLICAVEL | RH.4 | #292 `e0158e94` |
| RH.c.iInf_DN | equivalencia | [`ATK.NecessidadeRH.rh_iff_iInf_DN`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/NecessidadeRH.lean#L399) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.DN_tendsto | prova | [`ATK.RiemannConcrete.DN_tendsto_iInf`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/RiemannConcrete.lean#L69) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.unificada | equivalencia | [`ATK.UnifiedObligations.rh_unificada`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/UnifiedObligations.lean#L51) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.O1_limitada | equivalencia | [`ATK.UnifiedObligations.O1_iff_limitada`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/UnifiedObligations.lean#L81) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.baez_duarte | equivalencia | [`ATK.BaezDuarteBridge.baezDuarteCriterion`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/BaezDuarteBridge.lean#L369) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.bd_descarregado | descarga | [`ATK.VarreduraHipoteses.bd_descarregado`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/VarreduraHipoteses.lean#L25) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.energia_o | equivalencia | [`ATK.SetaDN.rh_iff_energia_o`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SetaDN.lean#L117) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.potencia_implica_rh | reducao | [`ATK.SetaDN.potencia_implica_rh`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SetaDN.lean#L52) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.soma_schur | equivalencia | [`ATK.GramSchur.rh_iff_soma_schur`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/GramSchur.lean#L187) | VERIFIED | NAO_APLICAVEL | RH.4 | #292 `e0158e94` |
| RH.c.log_diverge | equivalencia | [`ATK.GramSchur.rh_iff_log_diverge`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/GramSchur.lean#L255) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.DN_telescopia | prova | [`ATK.GramSchur.DN_telescopia`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/GramSchur.lean#L179) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.minorante_blocos | reducao | [`ATK.GramSchur.rh_de_minorante_blocos`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/GramSchur.lean#L213) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.residuo_serie | prova | [`ATK.ResiduoPontual.residualSq_serie`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ResiduoPontual.lean#L232) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.DN_le_serie | prova | [`ATK.ResiduoPontual.DN_le_serie`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ResiduoPontual.lean#L257) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.bloco_cota | prova | [`ATK.RotaNaoSuavizada.bloco_cota`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/RotaNaoSuavizada.lean#L45) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.cauda_abel | prova | [`ATK.ResiduoMoebius.cauda_abel`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ResiduoMoebius.lean#L210) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.residuo_log_deriv | prova | [`ATK.ZeroInfinito.residuo_log_deriv`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ZeroInfinito.lean#L175) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.zero_vezes_infinito | prova | [`ATK.CertificadosZeta.zero_vezes_infinito`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/CertificadosZeta.lean#L60) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.quebra | prova | [`ATK.QuebraNaoRH.quebra`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/QuebraNaoRH.lean#L28) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.pi01 | elo_aberto | [`ATK.LogicaClassica.RH_Pi01`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/LogicaClassica.lean#L76) | PROOF_REQUIRED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.c.dinf_incond | equivalencia | [`ATK.Incondicionais.DInfinito.rh_iff_dInf_eq_zero`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Incondicionais.lean) | VERIFIED | EQUIVALENTE | — |  `` |
| RH.c.entradas_incond | equivalencia | [`ATK.Incondicionais.FechamentoO1.entradas_iff_rh`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Incondicionais.lean) | VERIFIED | EQUIVALENTE | — |  `` |
| RH.c.bd_incond | equivalencia | [`ATK.Incondicionais.RHConvergence.rh_iff_limit_zero_of_criterion`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Incondicionais.lean) | VERIFIED | EQUIVALENTE | — |  `` |
| RH.r.rh2_sem_genero | refutacao | [`ATK.ElosFortalecidos.rh2_sem_genero_refutado`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ElosFortalecidos.lean#L62) | REFUTED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.r.rh4_finito | refutacao | [`ATK.ElosFortalecidos.rh4_finito_refutado`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ElosFortalecidos.lean#L72) | REFUTED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.r.cd3_insuficiente | refutacao | [`ATK.RHCD3Insuficiente.cd3_nao_suficiente`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/RHCD3Insuficiente.lean#L65) | REFUTED | NAO_APLICAVEL | RH.3 | #292 `e0158e94` |
| RH.r.logconcavidade | refutacao | [`ATK.XiTP.strict_logconcavity_not_sufficient_three`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/XiTP.lean#L371) | REFUTED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.r.logDerivPositivity | refutacao | [`ATK.Conditional.RiemannLogDerivative.LogDerivPositivity`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Conditional/RiemannLogDerivative.lean#L149) | REFUTED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.r.potencia | refutacao | [`ATK.SetaDN.DecaiPotencia`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SetaDN.lean#L40) | REFUTED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.r.uniforme | refutacao | [`ATK.SetaDN.uniforme_refutada`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SetaDN.lean#L238) | REFUTED | NAO_APLICAVEL | — | #292 `e0158e94` |
| RH.r.contracao | refutacao | [`ATK.FinalRoot.rota_contracao_morta`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FinalRoot.lean#L132) | REFUTED | NAO_APLICAVEL | — | #292 `e0158e94` |
| w_RH.F1 | equivalencia | [`ATK.SubelosRH.rh_iff_Z`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosRH.lean#L62) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |
| w_RH.F1.1 | prova | [`ATK.SubelosRH.Z_um`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosRH.lean#L38) | CLOSED_MATH | NAO_APLICAVEL | w_RH.F1 | #292 `e0158e94` |
| w_RH.F2 | equivalencia | [`ATK.SubelosRH.rh_iff_largura`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosRH.lean#L103) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |
| w_RH.F2.1 | prova | [`ATK.SubelosRH.largura_c`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosRH.lean#L96) | CLOSED_MATH | NAO_APLICAVEL | w_RH.F2 | #292 `e0158e94` |
| w_RH.F3 | equivalencia | [`ATK.SubelosRH.rh_iff_RHAte`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosRH.lean#L80) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |
| w_RH.F3.1 | prova | [`ATK.ZetaRetangulo.riemannAte_raiz`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ZetaRetangulo.lean#L179) | CLOSED_MATH | NAO_APLICAVEL | w_RH.F3 | #292 `e0158e94` |
| w_RH.F4 | equivalencia | [`ATK.SubelosRH.rh_iff_E`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosRH.lean#L167) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |
| w_RH.F4.1 | prova | [`ATK.SubelosRH.E_maior_que_um`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosRH.lean#L147) | CLOSED_MATH | NAO_APLICAVEL | w_RH.F4 | #292 `e0158e94` |
| w_RH.F5 | reducao | [`ATK.SubelosRH.rh_de_suaveLog`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosRH.lean#L132) | VERIFIED | MAIS_FORTE_OU_IGUAL | — | #292 `e0158e94` |
| w_RH.F6 | equivalencia | [`ATK.GramSchur.rh_iff_soma_schur`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/GramSchur.lean#L187) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |
| w_RH.F6.1 | prova | [`ATK.GramSchur.DN_succ`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/GramSchur.lean#L169) | CLOSED_MATH | NAO_APLICAVEL | w_RH.F6 | #292 `e0158e94` |
| w_RH.F7 | reducao | [`ATK.GramSchur.rh_de_minorante_blocos`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/GramSchur.lean#L213) | VERIFIED | MAIS_FORTE_OU_IGUAL | — | #292 `e0158e94` |
| w_RH.F8 | equivalencia | [`ATK.GramSchur.rh_iff_log_diverge`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/GramSchur.lean#L255) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |
| w_RH.F8.1 | prova | [`ATK.GramSchur.log_telescopia`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/GramSchur.lean#L242) | CLOSED_MATH | NAO_APLICAVEL | w_RH.F8 | #292 `e0158e94` |
| w_RH.F8.2 | prova | [`ATK.SetaDN.potencia_refutada_de_piso`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SetaDN.lean#L94) | REFUTED | NAO_APLICAVEL | w_RH.F8 | #292 `e0158e94` |

Subelos sem declaração Lean própria:

| família | subelo | estado | nota |
|---|---|---|---|
| w_RH.F1 | Z σ₀, 1/2 < σ₀ < 1 | OPEN_MATH | nenhum semiplano Re s ≥ σ₀ < 1 é conhecido livre de zeros; cada um é consequência de RH (Z_de_rh) |
| w_RH.F2 | f(t) = c/log(|t|+2) (de la Vallée Poussin) | PROOF_REQUIRED | teorema publicado, não formalizado; é mais forte que largura_c |
| w_RH.F2 | f ≡ constante δ > 0 | OPEN_MATH | equivale a Z(1 − δ) |
| w_RH.F3 | T < 14,13 | VERIFICATION_REQUIRED | primeiro zero certificado por Arb (registro/certificados_arb), sem certificado de kernel de ausência de zeros abaixo |
| w_RH.F3 | T finito qualquer | VERIFICATION_REQUIRED | verificação numérica publicada até 3·10¹², fora do kernel |
| w_RH.F4 | ε > 0,0471 | VERIFICATION_REQUIRED | ‖r_N‖² suavizado em N = 10⁴ certificado em [0,046662; 0,047092] (numerics/nyman_beurling_suave_cert.*), cota superior de D_N por DN_le_residualSq; certificado numérico, não de kernel |
| w_RH.F4 | ε → 0 | OPEN_MATH | é RH |
| w_RH.F5 | SuaveLog C | CONVERGING | ‖r_N‖²·ln N = 1,55 (N=10) → 0,43 (N=10⁴), ainda caindo; previsão BCF 0,0462 = piso de Burnol; não fecha |
| w_RH.F6 | D_N para N ≤ 64 | VERIFICATION_REQUIRED | Arb 384 bits com Gram de Vasyunin (registro/GRAM_SCHUR_20261223.json); D_64·ln 65 = 0,0475 contra 0,0462 previsto |
| w_RH.F7 | pontual a_n = c/((n+2) ln(n+2)) | VERIFICATION_REQUIRED | registrado como REFUTED em SUBELOS_20261222.json sem teorema do kernel; numérico, n isolados; α_11 ≈ 6,8·10⁻⁵, α_23 ≈ 2,5·10⁻⁵: a perda pontual cai abaixo de qualquer c/(n ln n) com c ≥ 0,003 nesses n; não decide a forma assintótica |
| w_RH.F7 | blocos diádicos a_j = c·ln 2/ln 2^{j+1} | CONVERGING | perdas por bloco 0,78; 0,63; 0,26; 0,21; 0,19 para N = 2…32, acima de ln2/ln2N; compatível com Burnol/BCF; não provado |
| w_RH.F8 | representação de D_N por modelo finito (Laurent/log iterado) com erro de truncamento controlado | OPEN_MATH |  |

## P vs NP

| id | papel | declaração | estado | relação com Pᵢ | depende | origem |
|---|---|---|---|---|---|---|
| w_PNP | terminal | [`ATK.EnunciadosOficiais.PNP`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EnunciadosOficiais.lean#L35) | PROOF_REQUIRED | NAO_APLICAVEL | PNP.1, w_PNP.F1 | #292 `e0158e94` |
| PNP.1 | elo_aberto | [`ATK.Conditional.PvsNP.SATNotInP`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Conditional/PvsNP.lean#L43) | OPEN_MATH | EQUIVALENTE | — | #292 `e0158e94` |
| PNP.c.sat_not_in_P | equivalencia | [`ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Conditional/PvsNP.lean#L61) | VERIFIED | NAO_APLICAVEL | PNP.1 | #292 `e0158e94` |
| PNP.c.modelo | equivalencia | [`ATK.EnunciadosOficiais.pnp_iff_modelo`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EnunciadosOficiais.lean#L61) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| PNP.c.cook_levin | prova | [`ATK.CookLevinNP.cookLevin`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/CookLevinNP.lean#L700) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| PNP.c.sat_em_NP | prova | [`ATK.SATemNP.sat_em_NP_modelo`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SATemNP.lean#L1303) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| PNP.c.P_sub_NP | prova | [`ATK.ModeloPNP.P_sub_NP`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ModeloPNP.lean#L234) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| PNP.c.ppoly | reducao | [`ATK.PemPpoly.p_ne_np_de_naoPpoly`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/PemPpoly.lean#L770) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| PNP.c.shannon | prova | [`ATK.Shannon.shannon`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Shannon.lean#L113) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| PNP.c.depende_modelo | prova | [`ATK.FinalRoot.pnp_depende_do_modelo`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FinalRoot.lean#L150) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| w_PNP.F1 | equivalencia | [`ATK.SubelosOutros.pne_np_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosOutros.lean#L60) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |

Subelos sem declaração Lean própria:

| família | subelo | estado | nota |
|---|---|---|---|
| w_PNP.F1 | SAT ∉ P | OPEN_MATH | equivalente a P ≠ NP com Cook–Levin, cuja linhagem está fora do ATKExtra |
| w_PNP.F1 | SAT ∉ TIME(n^k), k fixo | OPEN_MATH | família ∀ k após fixar SAT; nenhum k provado no modelo TM2 do kernel |

## Navier–Stokes

| id | papel | declaração | estado | relação com Pᵢ | depende | origem |
|---|---|---|---|---|---|---|
| w_NS | terminal | [`ATK.EnunciadosOficiais.NS`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EnunciadosOficiais.lean#L32) | PROOF_REQUIRED | NAO_APLICAVEL | NS.1, NS.2, w_NS.F1 | #292 `e0158e94` |
| NS.1 | elo_aberto | [`ATK.ObligationChains.NS_Desigualdade`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L132) | PROOF_REQUIRED | NAO_SUFICIENTE | — | #292 `e0158e94` |
| NS.2 | elo_aberto | [`ATK.Conditional.NavierStokes.EnstrophyAPrioriBound`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Conditional/NavierStokes.lean#L50) | OPEN_MATH | NAO_AVALIADO | — | #292 `e0158e94` |
| NS.c.clay | equivalencia | [`ATK.EnunciadosOficiais.ns_iff_clay`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EnunciadosOficiais.lean#L57) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| NS.c.clayA | equivalencia | [`ATK.LigacaoNS.clayA_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/LigacaoNS.lean#L116) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| NS.c.criterio | prova | [`ATK.NSCriterio.criterio`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/NSCriterio.lean#L227) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| NS.c.dado_pequeno | prova | [`ATK.ObligationChains.ns_dado_pequeno`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L139) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| NS.c.regime_abaixo | prova | [`ATK.UnifiedObligations.ns_regime_abaixo`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/UnifiedObligations.lean#L148) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| NS.c.ponto_exato | prova | [`ATK.UnifiedObligations.ns_ponto_exato`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/UnifiedObligations.lean#L141) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| NS.c.regime_acima | prova | [`ATK.UnifiedObligations.ns_regime_acima`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/UnifiedObligations.lean#L155) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| NS.c.taxa_leray | prova | [`ATK.NSExplosao.taxa_leray`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/NSExplosao.lean#L31) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| NS.c.depende_modelo | prova | [`ATK.FinalRoot.ns_depende_do_modelo`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/FinalRoot.lean#L137) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| w_NS.F1 | equivalencia | [`ATK.SubelosOutros.ns_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosOutros.lean#L33) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |
| w_NS.F1.1 | prova | [`ATK.SubelosOutros.nsDado_zero`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosOutros.lean#L45) | CLOSED_MATH | NAO_APLICAVEL | w_NS.F1 | #292 `e0158e94` |

Subelos sem declaração Lean própria:

| família | subelo | estado | nota |
|---|---|---|---|
| w_NS.F1 | u₀ pequeno em Ḣ^{1/2} (Fujita–Kato) | PROOF_REQUIRED | publicado, não formalizado |
| w_NS.F1 | u₀ axissimétrico sem swirl | PROOF_REQUIRED | publicado (Ukhovskii–Yudovich, Ladyzhenskaya) |
| w_NS.F1 | u₀ grande genérico | OPEN_MATH | é O3 |

## Yang–Mills

| id | papel | declaração | estado | relação com Pᵢ | depende | origem |
|---|---|---|---|---|---|---|
| w_YM | terminal | [`ATK.YMOS.YM_OS`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/YMOsterwalderSchrader.lean#L176) | PROOF_REQUIRED | NAO_APLICAVEL | YM.OS0, YM.OS1, YM.OS2, YM.OS3, YM.NG, YM.gap, YM.ponte, w_YM.F1 | #292 `e0158e94` |
| YM.0 | definicao | [`ATK.Conditional.YangMills.YMModel`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Conditional/YangMills.lean#L25) | PARAMETER_UNRESOLVED | NAO_APLICAVEL | — | #292 `e0158e94` |
| YM.OS0 | elo_aberto | [`ATK.YMOS.LimiteContinuo`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/YMOsterwalderSchrader.lean#L165) | PROOF_REQUIRED | NAO_AVALIADO | — | #292 `e0158e94` |
| YM.OS1 | elo_aberto | [`ATK.YMOS.OS1`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/YMOsterwalderSchrader.lean#L56) | PROOF_REQUIRED | NAO_AVALIADO | — | #292 `e0158e94` |
| YM.OS2 | elo_aberto | [`ATK.YMOS.OS2`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/YMOsterwalderSchrader.lean#L68) | PROOF_REQUIRED | NAO_AVALIADO | — | #292 `e0158e94` |
| YM.OS3 | elo_aberto | [`ATK.YMOS.OS3`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/YMOsterwalderSchrader.lean#L61) | PROOF_REQUIRED | NAO_AVALIADO | — | #292 `e0158e94` |
| YM.NG | elo_aberto | [`ATK.YMOS.NaoGaussiana`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/YMOsterwalderSchrader.lean#L97) | PROOF_REQUIRED | NAO_AVALIADO | — | #292 `e0158e94` |
| YM.gap | elo_aberto | [`ATK.YMOS.GapEuclidiano`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/YMOsterwalderSchrader.lean#L77) | PROOF_REQUIRED | NAO_AVALIADO | — | #292 `e0158e94` |
| YM.ponte | elo_aberto | [`ATK.ResiduoYM.OSConverse`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ResiduoYM.lean#L28) | PROOF_REQUIRED | NAO_AVALIADO | — | #292 `e0158e94` |
| YM.c.clay_nucleo | reducao | [`ATK.YMOficial.clay_implica_nucleo`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/YMOficial.lean#L157) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| YM.c.trivial | prova | [`ATK.YMOficial.trivial_nao_e_nao_trivial`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/YMOficial.lean#L203) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| w_YM.F1 | equivalencia | [`ATK.SubelosOutros.ym_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosOutros.lean#L80) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |

Subelos sem declaração Lean própria:

| família | subelo | estado | nota |
|---|---|---|---|
| w_YM.F1 | qualquer G compacto simples | OPEN_MATH | nenhum grupo com limite contínuo OS0–OS3, não gaussiano e lacuna construído; em 2D (não é o enunciado) há construções publicadas |

## Birch–Swinnerton-Dyer

| id | papel | declaração | estado | relação com Pᵢ | depende | origem |
|---|---|---|---|---|---|---|
| w_BSD | terminal | [`ATK.EnunciadosOficiais.BSD`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EnunciadosOficiais.lean#L38) | PROOF_REQUIRED | NAO_APLICAVEL | BSD.1, w_BSD.F1 | #292 `e0158e94` |
| BSD.1 | elo_aberto | [`ATK.Conditional.BSD.RankOpen`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Conditional/BSD.lean#L49) | OPEN_MATH | NAO_AVALIADO | — | #292 `e0158e94` |
| BSD.c.posto | equivalencia | [`ATK.LigacaoBSD.posto_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/LigacaoBSD.lean#L109) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| BSD.c.zero_posto | equivalencia | [`ATK.LigacaoBSD.zero_iff_posto_pos`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/LigacaoBSD.lean#L69) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| BSD.c.full | equivalencia | [`ATK.BSDRefinada.bsdFull_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/BSDRefinada.lean#L290) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| BSD.c.E32 | equivalencia | [`ATK.BSDRefinada.formula_E32_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/BSDRefinada.lean#L315) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| BSD.c.tamagawa | prova | [`ATK.BSDRefinada.tamagawa_eq_prod`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/BSDRefinada.lean#L116) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| BSD.c.mordell_weil | descarga | [`ATK.MordellWeilGeral.mordellWeil`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/MordellWeilGeral.lean#L275) | CLOSED_MATH | NAO_APLICAVEL | — | #292 `e0158e94` |
| BSD.c.mordell_weil_q | descarga | [`ATK.IntegracaoFCBSDMW.mordellWeilQ`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/IntegracaoFCBSDMW.lean#L31) | CLOSED_MATH | NAO_APLICAVEL | — | #292 `e0158e94` |
| BSD.c.hasse_weil_mod | reducao | [`ATK.IntegracaoFCBSDMW.hasseWeilQ_de_modularidade`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/IntegracaoFCBSDMW.lean#L36) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| w_BSD.F1 | equivalencia | [`ATK.SubelosOutros.bsd_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosOutros.lean#L89) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |

Subelos sem declaração Lean própria:

| família | subelo | estado | nota |
|---|---|---|---|
| w_BSD.F1 | posto analítico ≤ 1 (parte do posto) | PROOF_REQUIRED | Gross–Zagier–Kolyvagin + modularidade, publicados, não formalizados |
| w_BSD.F1 | fórmula refinada para curvas específicas | PROOF_REQUIRED | verificações publicadas para curvas de condutor pequeno; não no kernel |
| w_BSD.F1 | posto ≥ 2 | OPEN_MATH |  |

## Conjectura de Hodge

| id | papel | declaração | estado | relação com Pᵢ | depende | origem |
|---|---|---|---|---|---|---|
| w_Hodge | terminal | [`ATK.EnunciadosOficiais.Hodge`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EnunciadosOficiais.lean#L41) | WITNESS_REQUIRED | NAO_APLICAVEL | Hodge.0, Hodge.C, w_Hodge.F1 | #292 `e0158e94` |
| Hodge.0 | definicao | [`ATK.Conditional.Hodge.HodgeModel`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/Conditional/Hodge.lean#L24) | PARAMETER_UNRESOLVED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Hodge.C | definicao | [`ATK.HodgeOficial.ConstrucoesHodge`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/HodgeOficial.lean#L86) | WITNESS_REQUIRED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Hodge.c.XC_compacto | prova | [`ATK.HodgeAnalitico.compactSpace_XC`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/HodgeAnalitico.lean#L199) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Hodge.c.PN_hausdorff | prova | [`ATK.HodgeAnalitico.t2Space_PN`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/HodgeAnalitico.lean#L190) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Hodge.c.PN_variedade | prova | [`ATK.HodgeCartas.isManifold_PN`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/HodgeCartas.lean#L175) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Hodge.c.cl_zero | equivalencia | [`ATK.HodgeOficial.hodge_cl_zero_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/HodgeOficial.lean#L121) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| w_Hodge.F1 | equivalencia | [`ATK.SubelosOutros.hodge_iff`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosOutros.lean#L104) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |

Subelos sem declaração Lean própria:

| família | subelo | estado | nota |
|---|---|---|---|
| w_Hodge.F1 | p = 1 (Lefschetz (1,1)) | PROOF_REQUIRED | publicado; depende das construções C genuínas (WITNESS_REQUIRED) |
| w_Hodge.F1 | p = dim − 1 (via Lefschetz forte) | PROOF_REQUIRED | publicado |
| w_Hodge.F1 | 2 ≤ p ≤ dim − 2 | OPEN_MATH |  |

## Conjectura de Beal

| id | papel | declaração | estado | relação com Pᵢ | depende | origem |
|---|---|---|---|---|---|---|
| w_Beal | terminal | [`ATK.EnunciadosOficiais.Beal`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/EnunciadosOficiais.lean#L29) | PROOF_REQUIRED | NAO_APLICAVEL | Beal.1, w_Beal.F1, w_Beal.F2 | #292 `e0158e94` |
| Beal.1 | elo_aberto | [`ATK.ObligationChains.Beal_Caixas`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L103) | PROOF_REQUIRED | EQUIVALENTE | — | #292 `e0158e94` |
| Beal.c.caixas | equivalencia | [`ATK.UnifiedObligations.beal_iff_caixas`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/UnifiedObligations.lean#L113) | VERIFIED | NAO_APLICAVEL | Beal.1 | #292 `e0158e94` |
| Beal.c.de_caixas | reducao | [`ATK.ObligationChains.beal_de_caixas`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L106) | VERIFIED | NAO_APLICAVEL | Beal.1 | #292 `e0158e94` |
| Beal.c.caixa4 | habitante | [`ATK.ObligationChains.caixa4`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/ObligationChains.lean#L127) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Beal.c.caixa10 | habitante | [`ATK.BealCaixasReflexao.caixa10`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/BealCaixasReflexao.lean#L32) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Beal.c.familia | prova | [`ATK.BealUniforme.beal_familia`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/BealUniforme.lean#L48) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Beal.c.flt | prova | [`ATK.BealUniforme.sem_solucao_de_flt`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/BealUniforme.lean#L23) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Beal.c.descida | equivalencia | [`ATK.BealFermatDescent.beal_iff_residual_descida`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/BealFermatDescent.lean#L74) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Beal.c.residual | reducao | [`ATK.BealCompleto.residual_de_beal`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/BealCompleto.lean#L70) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Beal.c.pi01 | prova | [`ATK.LogicaClassica.beal_pi01`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/LogicaClassica.lean#L67) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Beal.c.falso_certificado | criterio_refutacao | [`ATK.LogicaClassica.beal_falso_certificado`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/LogicaClassica.lean#L71) | VERIFIED | NAO_APLICAVEL | — | #292 `e0158e94` |
| Beal.ext.FLT | elo_aberto | [`FermatLastTheorem`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/Mathlib/NumberTheory/FLT/Basic.lean#L57) | VERIFIED_EXTERNAL | NAO_AVALIADO | — |  `` |
| Beal.c.frey_mw | prova | [`ATK.PonteFreyMW.equacao_frey_mw`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/PonteFreyMW.lean#L77) | VERIFIED | NAO_APLICAVEL | — |  `` |
| Beal.c.kummer_lado | prova | [`ATK.KummerBernoulli.ladoBernoulli_31`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/KummerBernoulli.lean#L656) | VERIFIED | NAO_APLICAVEL | — |  `` |
| Beal.c.irregular_37 | prova | [`ATK.KummerBernoulli.irregular_37`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/KummerBernoulli.lean#L679) | VERIFIED | NAO_APLICAVEL | — |  `` |
| Beal.c.kummer | reducao | [`ATK.KummerBernoulli.bealFor_mdc_kummer`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/KummerBernoulli.lean#L691) | VERIFIED | NAO_APLICAVEL | Beal.c.kummer_lado |  `` |
| w_Beal.F1 | equivalencia | [`ATK.BealPartial.beal_iff_forall_bealFor`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/BealPartial.lean#L75) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |
| w_Beal.F1.1 | prova | [`ATK.SubelosBeal.bealFor_mdc`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosBeal.lean#L21) | CLOSED_MATH | NAO_APLICAVEL | w_Beal.F1 | #292 `e0158e94` |
| w_Beal.F1.2 | prova | [`ATK.SubelosBeal.bealFor_mdc_regular`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosBeal.lean#L34) | PROOF_REQUIRED | NAO_APLICAVEL | w_Beal.F1 | #292 `e0158e94` |
| w_Beal.F2 | equivalencia | [`ATK.UnifiedObligations.beal_iff_caixas`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/UnifiedObligations.lean#L113) | VERIFIED | EQUIVALENTE | — | #292 `e0158e94` |
| w_Beal.F2.1 | prova | [`ATK.SubelosBeal.caixa_ate_dez`](https://github.com/ShantiDraconis/M-Core/blob/e0158e9426b8c4417a347e77833473fcfb96a380/atk-kernel/ATK/SubelosBeal.lean#L51) | CLOSED_MATH | NAO_APLICAVEL | w_Beal.F2 | #292 `e0158e94` |

Subelos sem declaração Lean própria:

| família | subelo | estado | nota |
|---|---|---|---|
| w_Beal.F1 | p ∣ mdc(x,y,z), p primo irregular (37, 59, 67, 101, …) | PROOF_REQUIRED |  |
| w_Beal.F1 | mdc(x,y,z) ≤ 2 (residual O2) | OPEN_MATH | ATK.BealFermatRegular.beal_iff_residual_regular |
| w_Beal.F2 | B finito qualquer | VERIFICATION_REQUIRED | decidível (ATK.LogicaClassica: Π⁰₁); custo de decide cresce como B⁶ |

## Habitantes construídos no kernel (125)

- **G.exato** `ATK.FinalRootSpec.final_root_nonempty_iff` [VERIFIED] atk-kernel/ATK/FinalRootSpec.lean:121 · #292
- **G.exato_real** `ATK.FinalRootSpec.final_root_real_nonempty_iff` [VERIFIED] atk-kernel/ATK/FinalRootSpec.lean:159 · #292
- **G.produtores** `ATK.FinalRootSpec.produtores_de_final_root` [VERIFIED] atk-kernel/ATK/FinalRootSpec.lean:105 · #292
- **G.raiz** `ATK.FinalRoot.raiz_de_produtores` [VERIFIED] atk-kernel/ATK/FinalRoot.lean:81 · #292
- **G.classico_trivial** `MCore.Terminal.final_root_sete_classico` [VERIFIED] atk-kernel/ATK/TerminalObligationAudit.lean:99 · #292
- **G.math_para_classico** `ATK.Coexistence.math_to_classical` [VERIFIED] atk-kernel/ATK/Coexistence.lean:187 · #292
- **G.math_residuos** `ATK.Coexistence.final_root_math_residuos` [VERIFIED] atk-kernel/ATK/Coexistence.lean:179 · #292
- **G.FDE_RH_Beal** `ATK.FDEClosure.closedFDE_RH_Beal` [CLOSED_FDE] atk-kernel/ATK/FDEClosure.lean:40 · #292
- **G.fde_nao_decide** `ATK.FDEClosure.closed_fde_nao_decide` [VERIFIED] atk-kernel/ATK/FDEClosure.lean:55 · #292
- **G.convergente_nao_fecha** `ATK.ConvergenceLedger.converging_never_closes` [VERIFIED] atk-kernel/ATK/ConvergenceLedger.lean:159 · #292
- **G.sem_elo_mais_fraco** `ATK.MapaLacunas.sem_elo_estritamente_mais_fraco` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:33 · #292
- **G.elo_residual** `ATK.MapaLacunas.elo_residual_equivalente` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:29 · #292
- **G.conflito** `ATK.ConflictResolution.conflict_theorem` [VERIFIED] atk-kernel/ATK/ConflictResolution.lean:5 · #292
- **G.contexto_residual** `ATK.ConflictResolution.shared_context_residual` [VERIFIED] atk-kernel/ATK/ConflictResolution.lean:18 · #292
- **G.cauda** `ATK.TruncamentoCauda.estrita_nao_passa_ao_limite` [VERIFIED] atk-kernel/ATK/TruncamentoCauda.lean:88 · #292
- **G.testemunha_condicional** `ATK.ObligationChains.testemunhaFinalRoot` [VERIFIED] atk-kernel/ATK/ObligationChains.lean:150 · #292
- **RH.c.rh_iff_tn** `ATK.MapaLacunas.rh_iff_tn` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:44 · #292
- **RH.c.rh_de_tn** `ATK.ObligationChains.rh_de_tn` [VERIFIED] atk-kernel/ATK/ObligationChains.lean:41 · #292
- **RH.c.tn_janela** `ATK.ObligationChains.tn_janela` [VERIFIED] atk-kernel/ATK/ObligationChains.lean:70 · #292
- **RH.c.tn_cd3** `ATK.ObligationChains.tn_cd3` [VERIFIED] atk-kernel/ATK/ObligationChains.lean:74 · #292
- **RH.c.rh_de_dinf** `ATK.ObligationChains.rh_de_dinf` [VERIFIED] atk-kernel/ATK/ObligationChains.lean:95 · #292
- **RH.c.dinf_iff_tn** `ATK.MapaLacunas.dinf_iff_tn` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:72 · #292
- **RH.c.nao_rh_de_menor** `ATK.MapaLacunas.nao_rh_de_menor` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:48 · #292
- **RH.c.nao_rh_de_janela** `ATK.MapaLacunas.nao_rh_de_janela` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:54 · #292
- **RH.c.nao_rh_de_janelaK** `ATK.MapaLacunas.nao_rh_de_janelaK` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:59 · #292
- **RH.c.rh_iff_genero0** `ATK.XiCresc.rh_iff_genero0` [VERIFIED] atk-kernel/ATK/XiCrescimento.lean:349 · #292
- **RH.c.rh_iff_menores** `ATK.XiCresc.rh_iff_menores` [VERIFIED] atk-kernel/ATK/XiCrescimento.lean:340 · #292
- **RH.c.hadamard_tn** `ATK.Hadamard.hadamard_tn` [VERIFIED] atk-kernel/ATK/HadamardGenero0.lean:927 · #292
- **RH.c.edrei_inteira** `ATK.Edrei.edrei_inteira` [VERIFIED] atk-kernel/ATK/EdreiInteira.lean:545 · #292
- **RH.c.vazio** `ATK.ForaDaLinha.riemann_iff_vazio` [VERIFIED] atk-kernel/ATK/ForaDaLinha.lean:36 · #292
- **RH.c.circulo** `ATK.EsferaInversao.rh_iff_circulo` [VERIFIED] atk-kernel/ATK/EsferaInversao.lean:122 · #292
- **RH.c.disco** `ATK.EsferaInversao.naoRH_iff_disco` [VERIFIED] atk-kernel/ATK/EsferaInversao.lean:136 · #292
- **RH.c.truncados** `ATK.ZerosTruncados.naoRH_iff` [VERIFIED] atk-kernel/ATK/ZerosTruncados.lean:145 · #292
- **RH.c.DN** `ATK.NecessidadeRH.rh_iff_DN` [VERIFIED] atk-kernel/ATK/NecessidadeRH.lean:395 · #292
- **RH.c.iInf_DN** `ATK.NecessidadeRH.rh_iff_iInf_DN` [VERIFIED] atk-kernel/ATK/NecessidadeRH.lean:399 · #292
- **RH.c.DN_tendsto** `ATK.RiemannConcrete.DN_tendsto_iInf` [VERIFIED] atk-kernel/ATK/RiemannConcrete.lean:69 · #292
- **RH.c.unificada** `ATK.UnifiedObligations.rh_unificada` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:51 · #292
- **RH.c.O1_limitada** `ATK.UnifiedObligations.O1_iff_limitada` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:81 · #292
- **RH.c.baez_duarte** `ATK.BaezDuarteBridge.baezDuarteCriterion` [VERIFIED] atk-kernel/ATK/BaezDuarteBridge.lean:369 · #292
- **RH.c.bd_descarregado** `ATK.VarreduraHipoteses.bd_descarregado` [VERIFIED] atk-kernel/ATK/VarreduraHipoteses.lean:25 · #292
- **RH.c.energia_o** `ATK.SetaDN.rh_iff_energia_o` [VERIFIED] atk-kernel/ATK/SetaDN.lean:117 · #292
- **RH.c.potencia_implica_rh** `ATK.SetaDN.potencia_implica_rh` [VERIFIED] atk-kernel/ATK/SetaDN.lean:52 · #292
- **RH.c.soma_schur** `ATK.GramSchur.rh_iff_soma_schur` [VERIFIED] atk-kernel/ATK/GramSchur.lean:187 · #292
- **RH.c.log_diverge** `ATK.GramSchur.rh_iff_log_diverge` [VERIFIED] atk-kernel/ATK/GramSchur.lean:255 · #292
- **RH.c.DN_telescopia** `ATK.GramSchur.DN_telescopia` [VERIFIED] atk-kernel/ATK/GramSchur.lean:179 · #292
- **RH.c.minorante_blocos** `ATK.GramSchur.rh_de_minorante_blocos` [VERIFIED] atk-kernel/ATK/GramSchur.lean:213 · #292
- **RH.c.residuo_serie** `ATK.ResiduoPontual.residualSq_serie` [VERIFIED] atk-kernel/ATK/ResiduoPontual.lean:232 · #292
- **RH.c.DN_le_serie** `ATK.ResiduoPontual.DN_le_serie` [VERIFIED] atk-kernel/ATK/ResiduoPontual.lean:257 · #292
- **RH.c.bloco_cota** `ATK.RotaNaoSuavizada.bloco_cota` [VERIFIED] atk-kernel/ATK/RotaNaoSuavizada.lean:45 · #292
- **RH.c.cauda_abel** `ATK.ResiduoMoebius.cauda_abel` [VERIFIED] atk-kernel/ATK/ResiduoMoebius.lean:210 · #292
- **RH.c.residuo_log_deriv** `ATK.ZeroInfinito.residuo_log_deriv` [VERIFIED] atk-kernel/ATK/ZeroInfinito.lean:175 · #292
- **RH.c.zero_vezes_infinito** `ATK.CertificadosZeta.zero_vezes_infinito` [VERIFIED] atk-kernel/ATK/CertificadosZeta.lean:60 · #292
- **RH.c.quebra** `ATK.QuebraNaoRH.quebra` [VERIFIED] atk-kernel/ATK/QuebraNaoRH.lean:28 · #292
- **RH.c.dinf_incond** `ATK.Incondicionais.DInfinito.rh_iff_dInf_eq_zero` [VERIFIED] atk-kernel/ATK/Incondicionais.lean:0 · 
- **RH.c.entradas_incond** `ATK.Incondicionais.FechamentoO1.entradas_iff_rh` [VERIFIED] atk-kernel/ATK/Incondicionais.lean:0 · 
- **RH.c.bd_incond** `ATK.Incondicionais.RHConvergence.rh_iff_limit_zero_of_criterion` [VERIFIED] atk-kernel/ATK/Incondicionais.lean:0 · 
- **PNP.c.sat_not_in_P** `ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P` [VERIFIED] atk-kernel/ATK/Conditional/PvsNP.lean:61 · #292
- **PNP.c.modelo** `ATK.EnunciadosOficiais.pnp_iff_modelo` [VERIFIED] atk-kernel/ATK/EnunciadosOficiais.lean:61 · #292
- **PNP.c.cook_levin** `ATK.CookLevinNP.cookLevin` [VERIFIED] atk-kernel/ATK/CookLevinNP.lean:700 · #292
- **PNP.c.sat_em_NP** `ATK.SATemNP.sat_em_NP_modelo` [VERIFIED] atk-kernel/ATK/SATemNP.lean:1303 · #292
- **PNP.c.P_sub_NP** `ATK.ModeloPNP.P_sub_NP` [VERIFIED] atk-kernel/ATK/ModeloPNP.lean:234 · #292
- **PNP.c.ppoly** `ATK.PemPpoly.p_ne_np_de_naoPpoly` [VERIFIED] atk-kernel/ATK/PemPpoly.lean:770 · #292
- **PNP.c.shannon** `ATK.Shannon.shannon` [VERIFIED] atk-kernel/ATK/Shannon.lean:113 · #292
- **PNP.c.depende_modelo** `ATK.FinalRoot.pnp_depende_do_modelo` [VERIFIED] atk-kernel/ATK/FinalRoot.lean:150 · #292
- **NS.c.clay** `ATK.EnunciadosOficiais.ns_iff_clay` [VERIFIED] atk-kernel/ATK/EnunciadosOficiais.lean:57 · #292
- **NS.c.clayA** `ATK.LigacaoNS.clayA_iff` [VERIFIED] atk-kernel/ATK/LigacaoNS.lean:116 · #292
- **NS.c.criterio** `ATK.NSCriterio.criterio` [VERIFIED] atk-kernel/ATK/NSCriterio.lean:227 · #292
- **NS.c.dado_pequeno** `ATK.ObligationChains.ns_dado_pequeno` [VERIFIED] atk-kernel/ATK/ObligationChains.lean:139 · #292
- **NS.c.regime_abaixo** `ATK.UnifiedObligations.ns_regime_abaixo` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:148 · #292
- **NS.c.ponto_exato** `ATK.UnifiedObligations.ns_ponto_exato` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:141 · #292
- **NS.c.regime_acima** `ATK.UnifiedObligations.ns_regime_acima` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:155 · #292
- **NS.c.taxa_leray** `ATK.NSExplosao.taxa_leray` [VERIFIED] atk-kernel/ATK/NSExplosao.lean:31 · #292
- **NS.c.depende_modelo** `ATK.FinalRoot.ns_depende_do_modelo` [VERIFIED] atk-kernel/ATK/FinalRoot.lean:137 · #292
- **YM.c.clay_nucleo** `ATK.YMOficial.clay_implica_nucleo` [VERIFIED] atk-kernel/ATK/YMOficial.lean:157 · #292
- **YM.c.trivial** `ATK.YMOficial.trivial_nao_e_nao_trivial` [VERIFIED] atk-kernel/ATK/YMOficial.lean:203 · #292
- **BSD.c.posto** `ATK.LigacaoBSD.posto_iff` [VERIFIED] atk-kernel/ATK/LigacaoBSD.lean:109 · #292
- **BSD.c.zero_posto** `ATK.LigacaoBSD.zero_iff_posto_pos` [VERIFIED] atk-kernel/ATK/LigacaoBSD.lean:69 · #292
- **BSD.c.full** `ATK.BSDRefinada.bsdFull_iff` [VERIFIED] atk-kernel/ATK/BSDRefinada.lean:290 · #292
- **BSD.c.E32** `ATK.BSDRefinada.formula_E32_iff` [VERIFIED] atk-kernel/ATK/BSDRefinada.lean:315 · #292
- **BSD.c.tamagawa** `ATK.BSDRefinada.tamagawa_eq_prod` [VERIFIED] atk-kernel/ATK/BSDRefinada.lean:116 · #292
- **BSD.c.mordell_weil** `ATK.MordellWeilGeral.mordellWeil` [CLOSED_MATH] atk-kernel/ATK/MordellWeilGeral.lean:275 · #292
- **BSD.c.mordell_weil_q** `ATK.IntegracaoFCBSDMW.mordellWeilQ` [CLOSED_MATH] atk-kernel/ATK/IntegracaoFCBSDMW.lean:31 · #292
- **BSD.c.hasse_weil_mod** `ATK.IntegracaoFCBSDMW.hasseWeilQ_de_modularidade` [VERIFIED] atk-kernel/ATK/IntegracaoFCBSDMW.lean:36 · #292
- **Hodge.c.XC_compacto** `ATK.HodgeAnalitico.compactSpace_XC` [VERIFIED] atk-kernel/ATK/HodgeAnalitico.lean:199 · #292
- **Hodge.c.PN_hausdorff** `ATK.HodgeAnalitico.t2Space_PN` [VERIFIED] atk-kernel/ATK/HodgeAnalitico.lean:190 · #292
- **Hodge.c.PN_variedade** `ATK.HodgeCartas.isManifold_PN` [VERIFIED] atk-kernel/ATK/HodgeCartas.lean:175 · #292
- **Hodge.c.cl_zero** `ATK.HodgeOficial.hodge_cl_zero_iff` [VERIFIED] atk-kernel/ATK/HodgeOficial.lean:121 · #292
- **Beal.c.caixas** `ATK.UnifiedObligations.beal_iff_caixas` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:113 · #292
- **Beal.c.de_caixas** `ATK.ObligationChains.beal_de_caixas` [VERIFIED] atk-kernel/ATK/ObligationChains.lean:106 · #292
- **Beal.c.caixa4** `ATK.ObligationChains.caixa4` [VERIFIED] atk-kernel/ATK/ObligationChains.lean:127 · #292
- **Beal.c.caixa10** `ATK.BealCaixasReflexao.caixa10` [VERIFIED] atk-kernel/ATK/BealCaixasReflexao.lean:32 · #292
- **Beal.c.familia** `ATK.BealUniforme.beal_familia` [VERIFIED] atk-kernel/ATK/BealUniforme.lean:48 · #292
- **Beal.c.flt** `ATK.BealUniforme.sem_solucao_de_flt` [VERIFIED] atk-kernel/ATK/BealUniforme.lean:23 · #292
- **Beal.c.descida** `ATK.BealFermatDescent.beal_iff_residual_descida` [VERIFIED] atk-kernel/ATK/BealFermatDescent.lean:74 · #292
- **Beal.c.residual** `ATK.BealCompleto.residual_de_beal` [VERIFIED] atk-kernel/ATK/BealCompleto.lean:70 · #292
- **Beal.c.pi01** `ATK.LogicaClassica.beal_pi01` [VERIFIED] atk-kernel/ATK/LogicaClassica.lean:67 · #292
- **Beal.c.falso_certificado** `ATK.LogicaClassica.beal_falso_certificado` [VERIFIED] atk-kernel/ATK/LogicaClassica.lean:71 · #292
- **Beal.c.frey_mw** `ATK.PonteFreyMW.equacao_frey_mw` [VERIFIED] atk-kernel/ATK/PonteFreyMW.lean:77 · 
- **Beal.c.kummer_lado** `ATK.KummerBernoulli.ladoBernoulli_31` [VERIFIED] atk-kernel/ATK/KummerBernoulli.lean:656 · 
- **Beal.c.irregular_37** `ATK.KummerBernoulli.irregular_37` [VERIFIED] atk-kernel/ATK/KummerBernoulli.lean:679 · 
- **Beal.c.kummer** `ATK.KummerBernoulli.bealFor_mdc_kummer` [VERIFIED] atk-kernel/ATK/KummerBernoulli.lean:691 · 
- **w_RH.F1** `ATK.SubelosRH.rh_iff_Z` [VERIFIED] atk-kernel/ATK/SubelosRH.lean:62 · #292
- **w_RH.F1.1** `ATK.SubelosRH.Z_um` [CLOSED_MATH] atk-kernel/ATK/SubelosRH.lean:38 · #292
- **w_RH.F2** `ATK.SubelosRH.rh_iff_largura` [VERIFIED] atk-kernel/ATK/SubelosRH.lean:103 · #292
- **w_RH.F2.1** `ATK.SubelosRH.largura_c` [CLOSED_MATH] atk-kernel/ATK/SubelosRH.lean:96 · #292
- **w_RH.F3** `ATK.SubelosRH.rh_iff_RHAte` [VERIFIED] atk-kernel/ATK/SubelosRH.lean:80 · #292
- **w_RH.F3.1** `ATK.ZetaRetangulo.riemannAte_raiz` [CLOSED_MATH] atk-kernel/ATK/ZetaRetangulo.lean:179 · #292
- **w_RH.F4** `ATK.SubelosRH.rh_iff_E` [VERIFIED] atk-kernel/ATK/SubelosRH.lean:167 · #292
- **w_RH.F4.1** `ATK.SubelosRH.E_maior_que_um` [CLOSED_MATH] atk-kernel/ATK/SubelosRH.lean:147 · #292
- **w_RH.F5** `ATK.SubelosRH.rh_de_suaveLog` [VERIFIED] atk-kernel/ATK/SubelosRH.lean:132 · #292
- **w_RH.F6** `ATK.GramSchur.rh_iff_soma_schur` [VERIFIED] atk-kernel/ATK/GramSchur.lean:187 · #292
- **w_RH.F6.1** `ATK.GramSchur.DN_succ` [CLOSED_MATH] atk-kernel/ATK/GramSchur.lean:169 · #292
- **w_RH.F7** `ATK.GramSchur.rh_de_minorante_blocos` [VERIFIED] atk-kernel/ATK/GramSchur.lean:213 · #292
- **w_RH.F8** `ATK.GramSchur.rh_iff_log_diverge` [VERIFIED] atk-kernel/ATK/GramSchur.lean:255 · #292
- **w_RH.F8.1** `ATK.GramSchur.log_telescopia` [CLOSED_MATH] atk-kernel/ATK/GramSchur.lean:242 · #292
- **w_Beal.F1** `ATK.BealPartial.beal_iff_forall_bealFor` [VERIFIED] atk-kernel/ATK/BealPartial.lean:75 · #292
- **w_Beal.F1.1** `ATK.SubelosBeal.bealFor_mdc` [CLOSED_MATH] atk-kernel/ATK/SubelosBeal.lean:21 · #292
- **w_Beal.F2** `ATK.UnifiedObligations.beal_iff_caixas` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:113 · #292
- **w_Beal.F2.1** `ATK.SubelosBeal.caixa_ate_dez` [CLOSED_MATH] atk-kernel/ATK/SubelosBeal.lean:51 · #292
- **w_NS.F1** `ATK.SubelosOutros.ns_iff` [VERIFIED] atk-kernel/ATK/SubelosOutros.lean:33 · #292
- **w_NS.F1.1** `ATK.SubelosOutros.nsDado_zero` [CLOSED_MATH] atk-kernel/ATK/SubelosOutros.lean:45 · #292
- **w_PNP.F1** `ATK.SubelosOutros.pne_np_iff` [VERIFIED] atk-kernel/ATK/SubelosOutros.lean:60 · #292
- **w_YM.F1** `ATK.SubelosOutros.ym_iff` [VERIFIED] atk-kernel/ATK/SubelosOutros.lean:80 · #292
- **w_BSD.F1** `ATK.SubelosOutros.bsd_iff` [VERIFIED] atk-kernel/ATK/SubelosOutros.lean:89 · #292
- **w_Hodge.F1** `ATK.SubelosOutros.hodge_iff` [VERIFIED] atk-kernel/ATK/SubelosOutros.lean:104 · #292

## Não habitantes (refutações) (9)

- **RH.r.rh2_sem_genero** `ATK.ElosFortalecidos.rh2_sem_genero_refutado` [REFUTED] atk-kernel/ATK/ElosFortalecidos.lean:62 · #292 — refutado por `ATK.ElosFortalecidos.rh2_sem_genero_refutado`
- **RH.r.rh4_finito** `ATK.ElosFortalecidos.rh4_finito_refutado` [REFUTED] atk-kernel/ATK/ElosFortalecidos.lean:72 · #292 — refutado por `ATK.ElosFortalecidos.rh4_finito_refutado`
- **RH.r.cd3_insuficiente** `ATK.RHCD3Insuficiente.cd3_nao_suficiente` [REFUTED] atk-kernel/ATK/RHCD3Insuficiente.lean:65 · #292 — refutado por `ATK.RHCD3Insuficiente.cd3_nao_suficiente`
- **RH.r.logconcavidade** `ATK.XiTP.strict_logconcavity_not_sufficient_three` [REFUTED] atk-kernel/ATK/XiTP.lean:371 · #292 — refutado por `ATK.XiTP.strict_logconcavity_not_sufficient_three`
- **RH.r.logDerivPositivity** `ATK.Conditional.RiemannLogDerivative.LogDerivPositivity` [REFUTED] atk-kernel/ATK/Conditional/RiemannLogDerivative.lean:149 · #292 — refutado por `ATK.VarreduraHipoteses.nao_logDerivPositivity`
- **RH.r.potencia** `ATK.SetaDN.DecaiPotencia` [REFUTED] atk-kernel/ATK/SetaDN.lean:40 · #292 — refutado por `ATK.SetaDN.potencia_refutada_fora`, `ATK.SetaDN.potencia_refutada_de_piso`
- **RH.r.uniforme** `ATK.SetaDN.uniforme_refutada` [REFUTED] atk-kernel/ATK/SetaDN.lean:238 · #292 — refutado por `ATK.SetaDN.uniforme_refutada`
- **RH.r.contracao** `ATK.FinalRoot.rota_contracao_morta` [REFUTED] atk-kernel/ATK/FinalRoot.lean:132 · #292 — refutado por `ATK.FinalRoot.rota_contracao_morta`
- **w_RH.F8.2** `ATK.SetaDN.potencia_refutada_de_piso` [REFUTED] atk-kernel/ATK/SetaDN.lean:94 · #292 — refutado por `ATK.SetaDN.potencia_refutada_de_piso`

## Leis (equivalências certificadas) (46)

- **G.exato** `ATK.FinalRootSpec.final_root_nonempty_iff` [VERIFIED] atk-kernel/ATK/FinalRootSpec.lean:121 · #292
- **G.exato_real** `ATK.FinalRootSpec.final_root_real_nonempty_iff` [VERIFIED] atk-kernel/ATK/FinalRootSpec.lean:159 · #292
- **G.elo_residual** `ATK.MapaLacunas.elo_residual_equivalente` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:29 · #292
- **RH.c.rh_iff_tn** `ATK.MapaLacunas.rh_iff_tn` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:44 · #292
- **RH.c.dinf_iff_tn** `ATK.MapaLacunas.dinf_iff_tn` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:72 · #292
- **RH.c.rh_iff_genero0** `ATK.XiCresc.rh_iff_genero0` [VERIFIED] atk-kernel/ATK/XiCrescimento.lean:349 · #292
- **RH.c.rh_iff_menores** `ATK.XiCresc.rh_iff_menores` [VERIFIED] atk-kernel/ATK/XiCrescimento.lean:340 · #292
- **RH.c.vazio** `ATK.ForaDaLinha.riemann_iff_vazio` [VERIFIED] atk-kernel/ATK/ForaDaLinha.lean:36 · #292
- **RH.c.circulo** `ATK.EsferaInversao.rh_iff_circulo` [VERIFIED] atk-kernel/ATK/EsferaInversao.lean:122 · #292
- **RH.c.disco** `ATK.EsferaInversao.naoRH_iff_disco` [VERIFIED] atk-kernel/ATK/EsferaInversao.lean:136 · #292
- **RH.c.truncados** `ATK.ZerosTruncados.naoRH_iff` [VERIFIED] atk-kernel/ATK/ZerosTruncados.lean:145 · #292
- **RH.c.DN** `ATK.NecessidadeRH.rh_iff_DN` [VERIFIED] atk-kernel/ATK/NecessidadeRH.lean:395 · #292
- **RH.c.iInf_DN** `ATK.NecessidadeRH.rh_iff_iInf_DN` [VERIFIED] atk-kernel/ATK/NecessidadeRH.lean:399 · #292
- **RH.c.unificada** `ATK.UnifiedObligations.rh_unificada` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:51 · #292
- **RH.c.O1_limitada** `ATK.UnifiedObligations.O1_iff_limitada` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:81 · #292
- **RH.c.baez_duarte** `ATK.BaezDuarteBridge.baezDuarteCriterion` [VERIFIED] atk-kernel/ATK/BaezDuarteBridge.lean:369 · #292
- **RH.c.energia_o** `ATK.SetaDN.rh_iff_energia_o` [VERIFIED] atk-kernel/ATK/SetaDN.lean:117 · #292
- **RH.c.soma_schur** `ATK.GramSchur.rh_iff_soma_schur` [VERIFIED] atk-kernel/ATK/GramSchur.lean:187 · #292
- **RH.c.log_diverge** `ATK.GramSchur.rh_iff_log_diverge` [VERIFIED] atk-kernel/ATK/GramSchur.lean:255 · #292
- **RH.c.dinf_incond** `ATK.Incondicionais.DInfinito.rh_iff_dInf_eq_zero` [VERIFIED] atk-kernel/ATK/Incondicionais.lean:0 · 
- **RH.c.entradas_incond** `ATK.Incondicionais.FechamentoO1.entradas_iff_rh` [VERIFIED] atk-kernel/ATK/Incondicionais.lean:0 · 
- **RH.c.bd_incond** `ATK.Incondicionais.RHConvergence.rh_iff_limit_zero_of_criterion` [VERIFIED] atk-kernel/ATK/Incondicionais.lean:0 · 
- **PNP.c.sat_not_in_P** `ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P` [VERIFIED] atk-kernel/ATK/Conditional/PvsNP.lean:61 · #292
- **PNP.c.modelo** `ATK.EnunciadosOficiais.pnp_iff_modelo` [VERIFIED] atk-kernel/ATK/EnunciadosOficiais.lean:61 · #292
- **NS.c.clay** `ATK.EnunciadosOficiais.ns_iff_clay` [VERIFIED] atk-kernel/ATK/EnunciadosOficiais.lean:57 · #292
- **NS.c.clayA** `ATK.LigacaoNS.clayA_iff` [VERIFIED] atk-kernel/ATK/LigacaoNS.lean:116 · #292
- **BSD.c.posto** `ATK.LigacaoBSD.posto_iff` [VERIFIED] atk-kernel/ATK/LigacaoBSD.lean:109 · #292
- **BSD.c.zero_posto** `ATK.LigacaoBSD.zero_iff_posto_pos` [VERIFIED] atk-kernel/ATK/LigacaoBSD.lean:69 · #292
- **BSD.c.full** `ATK.BSDRefinada.bsdFull_iff` [VERIFIED] atk-kernel/ATK/BSDRefinada.lean:290 · #292
- **BSD.c.E32** `ATK.BSDRefinada.formula_E32_iff` [VERIFIED] atk-kernel/ATK/BSDRefinada.lean:315 · #292
- **Hodge.c.cl_zero** `ATK.HodgeOficial.hodge_cl_zero_iff` [VERIFIED] atk-kernel/ATK/HodgeOficial.lean:121 · #292
- **Beal.c.caixas** `ATK.UnifiedObligations.beal_iff_caixas` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:113 · #292
- **Beal.c.descida** `ATK.BealFermatDescent.beal_iff_residual_descida` [VERIFIED] atk-kernel/ATK/BealFermatDescent.lean:74 · #292
- **w_RH.F1** `ATK.SubelosRH.rh_iff_Z` [VERIFIED] atk-kernel/ATK/SubelosRH.lean:62 · #292
- **w_RH.F2** `ATK.SubelosRH.rh_iff_largura` [VERIFIED] atk-kernel/ATK/SubelosRH.lean:103 · #292
- **w_RH.F3** `ATK.SubelosRH.rh_iff_RHAte` [VERIFIED] atk-kernel/ATK/SubelosRH.lean:80 · #292
- **w_RH.F4** `ATK.SubelosRH.rh_iff_E` [VERIFIED] atk-kernel/ATK/SubelosRH.lean:167 · #292
- **w_RH.F6** `ATK.GramSchur.rh_iff_soma_schur` [VERIFIED] atk-kernel/ATK/GramSchur.lean:187 · #292
- **w_RH.F8** `ATK.GramSchur.rh_iff_log_diverge` [VERIFIED] atk-kernel/ATK/GramSchur.lean:255 · #292
- **w_Beal.F1** `ATK.BealPartial.beal_iff_forall_bealFor` [VERIFIED] atk-kernel/ATK/BealPartial.lean:75 · #292
- **w_Beal.F2** `ATK.UnifiedObligations.beal_iff_caixas` [VERIFIED] atk-kernel/ATK/UnifiedObligations.lean:113 · #292
- **w_NS.F1** `ATK.SubelosOutros.ns_iff` [VERIFIED] atk-kernel/ATK/SubelosOutros.lean:33 · #292
- **w_PNP.F1** `ATK.SubelosOutros.pne_np_iff` [VERIFIED] atk-kernel/ATK/SubelosOutros.lean:60 · #292
- **w_YM.F1** `ATK.SubelosOutros.ym_iff` [VERIFIED] atk-kernel/ATK/SubelosOutros.lean:80 · #292
- **w_BSD.F1** `ATK.SubelosOutros.bsd_iff` [VERIFIED] atk-kernel/ATK/SubelosOutros.lean:89 · #292
- **w_Hodge.F1** `ATK.SubelosOutros.hodge_iff` [VERIFIED] atk-kernel/ATK/SubelosOutros.lean:104 · #292

## Teoremas conectivos (15)

- **G.exato** `ATK.FinalRootSpec.final_root_nonempty_iff` [VERIFIED] atk-kernel/ATK/FinalRootSpec.lean:121 · #292
- **G.exato_real** `ATK.FinalRootSpec.final_root_real_nonempty_iff` [VERIFIED] atk-kernel/ATK/FinalRootSpec.lean:159 · #292
- **G.produtores** `ATK.FinalRootSpec.produtores_de_final_root` [VERIFIED] atk-kernel/ATK/FinalRootSpec.lean:105 · #292
- **G.raiz** `ATK.FinalRoot.raiz_de_produtores` [VERIFIED] atk-kernel/ATK/FinalRoot.lean:81 · #292
- **G.classico_trivial** `MCore.Terminal.final_root_sete_classico` [VERIFIED] atk-kernel/ATK/TerminalObligationAudit.lean:99 · #292
- **G.math_para_classico** `ATK.Coexistence.math_to_classical` [VERIFIED] atk-kernel/ATK/Coexistence.lean:187 · #292
- **G.math_residuos** `ATK.Coexistence.final_root_math_residuos` [VERIFIED] atk-kernel/ATK/Coexistence.lean:179 · #292
- **G.fde_nao_decide** `ATK.FDEClosure.closed_fde_nao_decide` [VERIFIED] atk-kernel/ATK/FDEClosure.lean:55 · #292
- **G.convergente_nao_fecha** `ATK.ConvergenceLedger.converging_never_closes` [VERIFIED] atk-kernel/ATK/ConvergenceLedger.lean:159 · #292
- **G.sem_elo_mais_fraco** `ATK.MapaLacunas.sem_elo_estritamente_mais_fraco` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:33 · #292
- **G.elo_residual** `ATK.MapaLacunas.elo_residual_equivalente` [VERIFIED] atk-kernel/ATK/MapaLacunas.lean:29 · #292
- **G.conflito** `ATK.ConflictResolution.conflict_theorem` [VERIFIED] atk-kernel/ATK/ConflictResolution.lean:5 · #292
- **G.contexto_residual** `ATK.ConflictResolution.shared_context_residual` [VERIFIED] atk-kernel/ATK/ConflictResolution.lean:18 · #292
- **G.cauda** `ATK.TruncamentoCauda.estrita_nao_passa_ao_limite` [VERIFIED] atk-kernel/ATK/TruncamentoCauda.lean:88 · #292
- **G.testemunha_condicional** `ATK.ObligationChains.testemunhaFinalRoot` [VERIFIED] atk-kernel/ATK/ObligationChains.lean:150 · #292

## Auditoria passa/falha do inventário (registro/ELOS_INVENTARIO_20261223.json)

| alvo | PASS incondicional | PASS condicional | FAIL |
|---|---|---|---|
| BSD | 10 | 17 | 0 |
| Beal | 24 | 11 | 0 |
| Hodge | 3 | 2 | 0 |
| NS | 2 | 0 | 0 |
| PNP | 5 | 2 | 0 |
| RH | 178 | 122 | 0 |
| YM | 2 | 4 | 0 |

Hipóteses que faltam (parâmetro exato) e quantos teoremas dependem de cada uma:

- `ATK.LigacaoBSD.Modularidade`: 8 — modularidade (Wiles; Breuil–Conrad–Diamond–Taylor), publicada, fora da Mathlib do atk-kernel
- `ATK.LigacaoBSD.MordellWeil`: 6 — PROVADA: ATK.MordellWeilGeral.mordellWeil
- `FermatLastTheorem`: 5 — provado em Lean fora do atk-kernel: atk-fermat/AtkFermat/Beal.lean (ATK.Fermat.fermat, anthropics/fermats-last-theorem 6e837e7, Mathlib v4.33.0); outra Mathlib, sem build registrado; Beal ⟺ resíduo incondicional lá é ATK.Fermat.beal_iff_residual_incondicional
- `ATK.FechamentoO1.NecessidadeRH`: 5 — PROVADA: ATK.ZeroClasses.LittlewoodMu.necessidadeRH
- `ATK.ObligationChains.RH_Edrei`: 4 — PROVADA: ATK.MapaLacunas.rh_edrei
- `ATK.FC.HasseWeil.HasseWeilQ`: 2 — continuação de L(E,s) (segue da modularidade), publicada, fora da Mathlib
- `ATK.BealDarmonMerel.DarmonMerel`: 2 — Darmon–Merel (1997), publicada, fora da Mathlib
- `ATK.Regimes.SuspeitaH1`: 2 — PARAMETRICA: predicado sobre variável do próprio enunciado (condição de domínio, não lacuna)
- `ATK.ZeroClasses.Zeta.NaoTrivial`: 2 — PARAMETRICA: predicado sobre variável do próprio enunciado (condição de domínio, não lacuna)
- `ATK.ClosedMathReal.Lacunas`: 2 — as lacunas reais (obrigações terminais): aberto
- `ATK.Termos.Hodge.ponteB5`: 2 — ponte B5 de Hodge: aberto
- `ATK.Termos.Hodge.produtorO5`: 2 — produtor O5 de Hodge: aberto
- `ATK.YMOficial.CompactaSimples`: 2 — NAO_E_PREMISSA_DE_TOPO: só aparece ao desdobrar a definição do alvo ou da conclusão
- `ATK.BSDInvariantes.MordellWeilFraco`: 1 — PROVADA: ATK.MordellWeilGeral.mordellWeilFraco
- `ATK.FC.BSD.MordellWeilQ`: 1 — PROVADA: ATK.IntegracaoFCBSDMW.mordellWeilQ
- `ATK.FC.HasseWeil.HasMeromorphicContinuation`: 1 — NAO_E_PREMISSA_DE_TOPO: só aparece ao desdobrar a definição do alvo ou da conclusão
- `ATK.LigacaoBSD.Continuacao`: 1 — PARAMETRICA: predicado sobre variável do próprio enunciado (condição de domínio, não lacuna)
- `ATK.Conditional.BSD.GrossZagierKolyvagin`: 1 — Gross–Zagier–Kolyvagin no modelo (B6): publicado, fora da Mathlib
- `ATK.Conditional.BSD.RankOpen`: 1 — produtor O6 (posto analítico ≥ 2): aberto
- `ATK.Conditional.BSD.RefinedOpen`: 1 — produtor O7 (fórmula refinada): aberto
- `ATK.ConcreteTerminalCertificate.ConcreteFive`: 1 — pacote de cinco produtores terminais: aberto
- `ATK.BealCompleto.ResidualFinal`: 1 — NAO_E_PREMISSA_DE_TOPO: só aparece ao desdobrar a definição do alvo ou da conclusão
- `ATK.Obstrucoes.ObstrucaoBeal`: 1 — PARAMETRICA: predicado sobre variável do próprio enunciado (condição de domínio, não lacuna)
- `ATK.HodgeOficial.Coerente`: 1 — PARAMETRICA: predicado sobre variável do próprio enunciado (condição de domínio, não lacuna)
- `ATK.IntegracaoFCPNP.Transcodificadores`: 1 — PROVADA: ATK.TranscodificadoresFC.transcodificadores
- `ATK.Termos.PNP.FielL2`: 1 — PARAMETRICA: predicado sobre variável do próprio enunciado (condição de domínio, não lacuna)
- `ATK.QuasiRiemann.ZeroLivreAcima`: 1 — PARAMETRICA: predicado sobre variável do próprio enunciado (condição de domínio, não lacuna)
- `ATK.QuasiRiemann.QuasiRH`: 1 — zero-free em Re s > 7/8: aberto
- `ATK.ZeroClasses.BDTheta.PisoPonderado`: 1 — PROVADA: ATK.ZeroClasses.BDPisoExato.pisoPonderado
- `ATK.ZeroClasses.Lagarias.RecMonotonia`: 1 — PROVADA: ATK.ZeroClasses.LagariasHadamard.rec_monotonia
- `ATK.ZeroClasses.Lagarias.RecLagarias`: 1 — PROVADA: ATK.ZeroClasses.LagariasHadamard.rec_lagarias
- `ATK.ZeroClasses.PontesRH.PonteDeBruijnNewman`: 1 — de Bruijn–Newman (RH ⟺ Λ ≤ 0), publicada, fora da Mathlib
- `ATK.ZeroClasses.PontesRH.PonteRodgersTao`: 1 — Rodgers–Tao (2020), publicada, fora da Mathlib
- `ATK.FechamentoO1.RiemannVonMangoldt`: 1 — PROVADA: ATK.ZeroClasses.RvM.riemannVonMangoldt
- `ATK.FechamentoO1.HadamardXi`: 1 — PROVADA: ATK.ZeroClasses.Hadamard.hadamardXi
- `ATK.FechamentoO1.LittlewoodSobRH`: 1 — PROVADA: ATK.ZeroClasses.LittlewoodRH.littlewoodSobRH
- `ATK.ZeroClasses.Forcar.Hext`: 1 — hipótese de existência do lado de refutação
- `ATK.ZeroClasses.IrrRe`: 1 — PARAMETRICA: predicado sobre variável do próprio enunciado (condição de domínio, não lacuna)

### Descarga dos PASS condicionais (registro/DESCARGAS_CONDICIONAIS_20261223.json)

| alvo | DESCARREGADO | DESCARGA_PARCIAL | SO_DOMINIO | CONSEQUENCIA_DO_ALVO | CRITERIO_DE_REFUTACAO | HIPOTESE_ABERTA |
|---|---|---|---|---|---|---|
| BSD | 2 | 6 | 0 | 3 | 0 | 6 |
| Beal | 0 | 0 | 0 | 4 | 1 | 6 |
| Hodge | 0 | 0 | 2 | 0 | 0 | 0 |
| PNP | 1 | 0 | 1 | 0 | 0 | 0 |
| RH | 15 | 2 | 18 | 74 | 8 | 5 |
| YM | 0 | 0 | 0 | 2 | 1 | 1 |
| total | 18 | 8 | 21 | 83 | 10 | 18 |

- **DESCARREGADO**: toda hipótese aberta do enunciado é teorema do kernel; a versão incondicional está nomeada
- **DESCARGA_PARCIAL**: parte das hipóteses é teorema do kernel; as restantes ficam listadas (abertas)
- **SO_DOMINIO**: só condições de domínio sobre as variáveis do próprio enunciado (ε > 0, s ∈ S…): incondicional no domínio
- **CONSEQUENCIA_DO_ALVO**: a hipótese é o próprio alvo Pᵢ (elo do tipo Pᵢ → X)
- **CRITERIO_DE_REFUTACAO**: a hipótese é do lado de refutação (X → ¬Pᵢ); fica nomeada, não se descarrega
- **HIPOTESE_ABERTA**: depende de hipótese nomeada ainda aberta no kernel

| elo condicional | classe | versão sem a hipótese | estado | hipóteses restantes |
|---|---|---|---|---|
| `ATK.BSDPortoes.clay_fiel` | DESCARGA_PARCIAL | `ATK.DescargaCondicionais.clay_fiel_mod` | VERIFICATION_REQUIRED | `ATK.LigacaoBSD.Modularidade` |
| `ATK.BSDRefinada.bsdFull_iff` | DESCARGA_PARCIAL | `ATK.LigacaoBSDMW.bsdFull_iff_mod` | COMPILADO_NO_MAIN | `ATK.LigacaoBSD.Modularidade` |
| `ATK.BSDRefinada.bsdFull_iff_fraco` | DESCARGA_PARCIAL | `ATK.LigacaoBSDMW.bsdFull_iff_mod` | COMPILADO_NO_MAIN | `ATK.LigacaoBSD.Modularidade` |
| `ATK.IntegracaoFCBSD.clayBSD_iff_weak` | DESCARGA_PARCIAL | `ATK.IntegracaoFCBSDMW.clayBSD_iff_weak` | COMPILADO_NO_MAIN | `ATK.FC.HasseWeil.HasseWeilQ` |
| `ATK.LigacaoBSD.posto_iff` | DESCARGA_PARCIAL | `ATK.LigacaoBSDMW.posto_iff_mod` | COMPILADO_NO_MAIN | `ATK.LigacaoBSD.Modularidade` |
| `ATK.LigacaoBSDTestes.taylor_iff` | DESCARREGADO | `ATK.LigacaoBSDMW.taylor_iff_incondicional` | COMPILADO_NO_MAIN | — |
| `ATK.LigacaoBSDTestes.taylor_of_clay` | DESCARREGADO | `ATK.DescargaCondicionais.taylor_of_clay` | VERIFICATION_REQUIRED | — |
| `ATK.BSDContinuationBound.full_of_remaining` | DESCARGA_PARCIAL | `ATK.Intersections.BSDCertifiedEdges.full_iff_branches` | COMPILADO_NO_MAIN | `ATK.Conditional.BSD.GrossZagierKolyvagin`, `ATK.Conditional.BSD.RankOpen`, `ATK.Conditional.BSD.RefinedOpen` |
| `ATK.IntegracaoFCPNP.pneNP_iff_fc` | DESCARREGADO | `ATK.TranscodificadoresFC.pneNP_iff_fc_incondicional` | COMPILADO_NO_MAIN | — |
| `ATK.DBN.rh_iff_Lambda_eq_zero` | DESCARGA_PARCIAL | `ATK.DescargaCondicionais.rh_iff_Lambda_eq_zero` | VERIFICATION_REQUIRED | `ATK.DescargaCondicionais.DeBruijnNaoVazio`, `ATK.DescargaCondicionais.NewmanLimitado`, `ATK.DescargaCondicionais.DeBruijnMonotono`, `ATK.DescargaCondicionais.RodgersTaoDBN` |
| `ATK.DBN.rh_iff_Lambda_le_zero` | DESCARGA_PARCIAL | `ATK.DBNF.rh_iff_Lambda_le_zero'` | COMPILADO_NO_MAIN | `ATK.DescargaCondicionais.DeBruijnNaoVazio`, `ATK.DescargaCondicionais.NewmanLimitado`, `ATK.DescargaCondicionais.DeBruijnMonotono` |
| `ATK.DBNF.rh_iff_Lambda_le_zero'` | HIPOTESE_ABERTA | `ATK.DescargaCondicionais.rh_iff_Lambda_le_zero` | VERIFICATION_REQUIRED | `ATK.DescargaCondicionais.DeBruijnNaoVazio`, `ATK.DescargaCondicionais.NewmanLimitado`, `ATK.DescargaCondicionais.DeBruijnMonotono` |
| `ATK.DInfinito.rh_iff_dInf_eq_zero` | DESCARREGADO | `ATK.DescargaCondicionais.rh_iff_dInf_eq_zero` | VERIFICATION_REQUIRED | — |
| `ATK.FechamentoO1.entradas_iff_rh` | DESCARREGADO | `ATK.DescargaCondicionais.entradas_iff_rh` | VERIFICATION_REQUIRED | — |
| `ATK.FechamentoO1.rh_iff_DN` | DESCARREGADO | `ATK.ZeroClasses.LittlewoodMu.rh_iff_DN_classico` | COMPILADO_NO_MAIN | — |
| `ATK.NecessidadeBD.rh_iff_DN_of_entradas` | DESCARREGADO | `ATK.ZeroClasses.LittlewoodMu.rh_iff_DN_classico` | COMPILADO_NO_MAIN | — |
| `ATK.ObligationChains.rh_iff_tn` | DESCARREGADO | `ATK.MapaLacunas.rh_iff_tn` | COMPILADO_NO_MAIN | — |
| `ATK.RHConvergence.rh_iff_limit_zero_of_criterion` | DESCARREGADO | `ATK.DescargaCondicionais.rh_iff_iInf_bdDistSq` | VERIFICATION_REQUIRED | — |
| `ATK.ZeroClasses.BDTheta.rh_iff_taxa_de_piso` | DESCARREGADO | `ATK.ZeroClasses.BDPisoExato.rh_iff_taxa_um` | COMPILADO_NO_MAIN | — |
| `ATK.ZeroClasses.Lagarias.monotonia_iff_RH_de` | DESCARREGADO | `ATK.ZeroClasses.LagariasHadamard.monotonia_iff_RH` | COMPILADO_NO_MAIN | — |
| `ATK.ZeroClasses.Lagarias.positividade_iff_RH_de` | DESCARREGADO | `ATK.ZeroClasses.LagariasHadamard.positividade_iff_RH` | COMPILADO_NO_MAIN | — |
| `ATK.DBN.Lambda_le_zero_of_rh` | HIPOTESE_ABERTA | `ATK.DescargaCondicionais.Lambda_le_zero_of_rh` | VERIFICATION_REQUIRED | `ATK.DescargaCondicionais.NewmanLimitado` |
| `ATK.DBN.rh_todo_t` | HIPOTESE_ABERTA | `ATK.DescargaCondicionais.rh_todo_t` | VERIFICATION_REQUIRED | `ATK.DescargaCondicionais.DeBruijnMonotono` |
| `ATK.FechamentoO1.NecessidadeRH.deducao` | DESCARREGADO | `ATK.ZeroClasses.LittlewoodMu.entradas` | COMPILADO_NO_MAIN | — |
| `ATK.FechamentoO1.NecessidadeRH.littlewood` | DESCARREGADO | `ATK.ZeroClasses.LittlewoodRH.littlewoodSobRH` | COMPILADO_NO_MAIN | — |
| `ATK.JanelasOrdemK.nao_rh_de_janelaK` | DESCARREGADO | `ATK.MapaLacunas.nao_rh_de_janelaK` | COMPILADO_NO_MAIN | — |
| `ATK.NecessidadeBD.necessidade_de_entradas` | DESCARREGADO | `ATK.DescargaCondicionais.necessidade_de_entradas` | VERIFICATION_REQUIRED | — |
| `ATK.ObligationChains.nao_rh_de_janela` | DESCARREGADO | `ATK.MapaLacunas.nao_rh_de_janela` | COMPILADO_NO_MAIN | — |
| `ATK.ObligationChains.nao_rh_de_menor` | DESCARREGADO | `ATK.MapaLacunas.nao_rh_de_menor` | COMPILADO_NO_MAIN | — |
| `ATK.UnifiedObligations.rh_lado_refutacao` | CRITERIO_DE_REFUTACAO | `ATK.DescargaCondicionais.dinf_refuta` | VERIFICATION_REQUIRED | — |
| `ATK.UnifiedObligations.rh_refutacao_de_margem` | CRITERIO_DE_REFUTACAO | `ATK.DescargaCondicionais.margem_refuta` | VERIFICATION_REQUIRED | — |
| `ATK.ZeroClasses.Hipotetico.ramo_irracional_refuta` | CRITERIO_DE_REFUTACAO | `ATK.DescargaCondicionais.ramo_irracional_refuta` | VERIFICATION_REQUIRED | — |
| `ATK.ZeroClasses.Hipotetico.ramo_racional_refuta` | CRITERIO_DE_REFUTACAO | `ATK.DescargaCondicionais.ramo_racional_refuta` | VERIFICATION_REQUIRED | — |

Módulo Lean: `atk-kernel/ATK/DescargaCondicionais.lean` (VERIFICATION_REQUIRED).

## Instrumentos (não fecham nada)

| id | caminho | estado | elo | nota |
|---|---|---|---|---|
| I.suavizado | `numerics/nyman_beurling_suave_cert.py` | CONVERGING | RH.ULB | rota suavizada μ(k)(1−ln k/ln N): ‖r‖² certificado até N = 10⁴ (0,0469 ± 0,0002), ainda caindo |
| I.lambdaN | `numerics/lambda_N_moebius_corrigido_cert.json` | VERIFICATION_REQUIRED | RH.ULB | Λ_N certificado até N = 3000 para μ truncado corrigido; W_N estável ≈ 0,033–0,038 |
| I.arb_zeta | `registro/certificados_arb/zeta_ABC_20261222.json` | VERIFICATION_REQUIRED | RH.c.zero_vezes_infinito | primeiro zero e zero de P₅₀ por Arb; lacuna de kernel registrada |
| I.xi_janelas | `atk-kernel/numerics/xi_janelas_ordem4_6.json` | VERIFICATION_REQUIRED | RH.3k | janelas de ordem 4–6 dos aₙ de Ξ (numérico) |
| I.gram_schur | `numerics/gram_schur_arb.json` | VERIFICATION_REQUIRED | RH.c.minorante_blocos | D_N por Gram de Vasyunin em bolas Arb (384 bits) até N = 64; D_64·ln 65 ≈ 0,0475; fórmula de Vasyunin fora do kernel |
| I.smtlib | `formatos/smtlib` | VERIFICATION_REQUIRED | RH.3 | 39 restrições SMT-LIB (janelas finitas, contraexemplos); instrumento |

## Inventário de elos do kernel (registro/ELOS_INVENTARIO_20261223.json)

Varredura automática (atk-kernel/scripts/ElosSweep.lean (lake env lean --run, sobre ATK + ATKExtra do main 6d0c705)): todo teorema do ATK cuja conclusão ou hipótese é um Pᵢ.

| alvo | classe | quantidade |
|---|---|---|
| BSD | EQUIV | 10 |
| BSD | EQUIV_condicional | 11 |
| BSD | NECESSARIO_condicional | 4 |
| BSD | SUFICIENTE_condicional | 2 |
| Beal | EQUIV | 23 |
| Beal | EQUIV_NEG | 1 |
| Beal | EQUIV_condicional | 6 |
| Beal | NECESSARIO_condicional | 5 |
| Hodge | EQUIV | 3 |
| Hodge | EQUIV_condicional | 2 |
| NS | EQUIV | 2 |
| PNP | EQUIV | 5 |
| PNP | EQUIV_condicional | 2 |
| RH | EQUIV | 118 |
| RH | EQUIV_NEG | 13 |
| RH | EQUIV_condicional | 19 |
| RH | NECESSARIO | 47 |
| RH | NECESSARIO_condicional | 103 |
| YM | EQUIV | 2 |
| YM | NECESSARIO_condicional | 4 |

Classes: EQUIV: teorema G ↔ Pᵢ (elo equivalente; não é mais fraco nem mais forte); EQUIV_NEG: G ↔ ¬Pᵢ; SUFICIENTE: conclusão Pᵢ (as hipóteses formam um elo mais forte ou igual); NECESSARIO: Pᵢ é hipótese (a conclusão é consequência de Pᵢ: subelo mais fraco, ou elo condicional); REFUTA: conclusão ¬Pᵢ


## Pacotes por módulo (modulos/)

| módulo | pasta | estado | declarações |
|---|---|---|---|
| ATK.BaezDuarteBridge | `modulos/BaezDuarteBridge/` (.lean, .json, .log, .tex, .pdf) | VERIFIED | 25 |
| ATK.BarreiraZero | `modulos/BarreiraZero/` (.lean, .json, .log, .tex, .pdf) | VERIFIED | 17 |
| ATK.DInfinito | `modulos/DInfinito/` (.lean, .json, .log, .tex, .pdf) | VERIFIED | 9 |
| ATK.DiscreteLoss | `modulos/DiscreteLoss/` (.lean, .json, .log, .tex, .pdf) | VERIFIED | 3 |
| ATK.IndeterminacyStates | `modulos/IndeterminacyStates/` (.lean, .json, .log, .tex, .pdf) | VERIFIED | 60 |
| ATK.LogarithmicLoss | `modulos/LogarithmicLoss/` (.lean, .json, .log, .tex, .pdf) | VERIFIED | 3 |
| ATK.NecessidadeRH | `modulos/NecessidadeRH/` (.lean, .json, .log, .tex, .pdf) | VERIFIED | 21 |
| ATK.RelacionalDN | `modulos/RelacionalDN/` (.lean, .json, .log, .tex, .pdf) | VERIFIED | 14 |
| ATK.RiemannConcrete | `modulos/RiemannConcrete/` (.lean, .json, .log, .tex, .pdf) | VERIFIED | 13 |
| ATK.RiemannStates | `modulos/RiemannStates/` (.lean, .json, .log, .tex, .pdf) | VERIFIED | 9 |
| HerancaRH | `modulos/HerancaRH/` (.lean, .json, .log, .tex, .pdf) | VERIFICATION_REQUIRED | 19 | importa a prova externa grh-lean (módulo Main); pela regra do titular, prova externa só como referência e fora das cadeias de fechamento; não compilado neste pacote
| ClosureCalculus | `modulos/ClosureCalculus/` (.lean, .json, .log, .tex, .pdf) | VERIFICATION_REQUIRED | 67 | projeto raiz (lean-toolchain v4.19.0, Mathlib v4.19.0, `import Mathlib` inteiro); não compilado neste ambiente (atk-kernel usa Lean 4.35.0)

## Reprodução

```
cd atk-kernel
lake build FINAL_ROOT
python3 FINAL_ROOT/gerador/gen_final_root.py all
python3 FINAL_ROOT/FINAL_ROOT.py verificar
```
