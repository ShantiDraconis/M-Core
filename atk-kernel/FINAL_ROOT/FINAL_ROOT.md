<!-- FINAL_ROOT.md — gerado por FINAL_ROOT.py; editar as fontes e regenerar. -->

# FINAL_ROOT

Uma única matemática em vários formatos. A autoridade é [`FINAL_ROOT.lean`](FINAL_ROOT.lean); [`FINAL_ROOT.json`](FINAL_ROOT.json) é o índice; os demais formatos são gerados por [`FINAL_ROOT.py`](FINAL_ROOT.py) e não substituem nenhum termo do kernel.

## Estado

- Tipo terminal: `FINAL_ROOT.FinalRootReal H Y c f pr e` — **sem habitante**.
- Campos com termo no kernel: **2/14** (nsB3, mordellWeil).
- Resíduo exato (12): rh, beal, nsO3, pnp, modularidade, bsdB6, bsdO6, bsdO7, hodgeB5, hodgeO5, ymB7, ymO8.
- Registro do Railway (`convergencia.py`): FINAL_ROOT_real **1/14**, CLOSED_MATH [0, 0, 0, 100], OPEN_MATH [0, 0, 0, 100] (sincronizado em 2026-12-22T07:56:00Z).
- Divergência registro × kernel: mordellWeil tem termo no kernel mas está `sem_registro` em `convergencia.py`; por isso o registro conta 1/14.
- Certificado: `OPEN`, `terminal_certified = false`. O alvo `FINAL_ROOT` ainda não foi compilado.

## Cadeia demonstrativa

| teorema | enunciado | onde |
|---|---|---|
| `ATK.FinalRootSpec.final_root_real_nonempty_iff` | `theorem final_root_real_nonempty_iff (H : ATK.Conditional.Hodge.HodgeModel.{0, 0}) (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (c f pr e : Prop) : Nonempty (FINAL_ROOT (SReal H Y c f pr e)) ↔ c ∧ f ∧ pr ∧ e ∧ ATK.C` | [atk-kernel/ATK/FinalRootSpec.lean:161](https://github.com/ShantiDraconis/M-Core/blob/cc8bd5bf2e6c3345c95931f30684626616fd58fd/atk-kernel/ATK/FinalRootSpec.lean#L161) |
| `ATK.ConcreteProofGraph.exact_fields_iff` | `theorem exact_fields_iff (H : HModel) (Y : YModel) : (∀ i : Endpoint, statement H Y i) ↔ ATK.ClosedMathReal.Lacunas H Y` | [atk-kernel/ATK/ConcreteProofGraph.lean:42](https://github.com/ShantiDraconis/M-Core/blob/5840816b873b179c074c4f2578a4f00bcabca19b/atk-kernel/ATK/ConcreteProofGraph.lean#L42) |
| `ATK.ClosedMathReal.closedMath_real` | `theorem closedMath_real {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}} {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (L : Lacunas H Y) : ClosedMathRealAlvo H Y` | [atk-kernel/ATK/ClosedMathReal.lean:82](https://github.com/ShantiDraconis/M-Core/blob/e365686f06ac5fb4115b2714eae87f23379a4ec8/atk-kernel/ATK/ClosedMathReal.lean#L82) |
| `ATK.ClosedMathReal.tres_lacunas_iff` | `theorem tres_lacunas_iff : (RH.produtor ∧ Beal.produtor ∧ PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT) ↔ (RiemannHypothesis ∧ ATK.Conditional.Beal.BealConjecture ∧ ATK.LigacaoPNP.PneNP)` | [atk-kernel/ATK/ClosedMathReal.lean:113](https://github.com/ShantiDraconis/M-Core/blob/e365686f06ac5fb4115b2714eae87f23379a4ec8/atk-kernel/ATK/ClosedMathReal.lean#L113) |
| `ATK.ClosedMathReal.sem_lacunas_se_refutado` | `theorem sem_lacunas_se_refutado {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}} {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (h : ¬ EnunciadosReais) : IsEmpty (Lacunas H Y)` | [atk-kernel/ATK/ClosedMathReal.lean:119](https://github.com/ShantiDraconis/M-Core/blob/e365686f06ac5fb4115b2714eae87f23379a4ec8/atk-kernel/ATK/ClosedMathReal.lean#L119) |
| `ATK.ConcreteProofGraph.verified_initial` | `theorem verified_initial (H : HModel) (Y : YModel) : ∀ i ∈ initial, statement H Y i` | [atk-kernel/ATK/ConcreteProofGraph.lean:67](https://github.com/ShantiDraconis/M-Core/blob/5840816b873b179c074c4f2578a4f00bcabca19b/atk-kernel/ATK/ConcreteProofGraph.lean#L67) |
| `ATK.ConcreteProofGraph.modularity_from_o7` | `theorem modularity_from_o7 (H : HModel) (Y : YModel) (C : Set Endpoint) (h : Endpoint.bsdO7 ∈ C) : Endpoint.modularidade ∈ deductiveClosure (statement H Y) (verifiedRules H Y) C` | [atk-kernel/ATK/ConcreteProofGraph.lean:85](https://github.com/ShantiDraconis/M-Core/blob/5840816b873b179c074c4f2578a4f00bcabca19b/atk-kernel/ATK/ConcreteProofGraph.lean#L85) |
| `ATK.ConcreteProofGraph.not_empty_at_initial` | `theorem not_empty_at_initial (H : HModel) (Y : YModel) : rigidCore (Set.univ : Set Endpoint) (deductiveClosure (statement H Y) (verifiedRules H Y) initial) ≠ ∅` | [atk-kernel/ATK/ConcreteProofGraph.lean:108](https://github.com/ShantiDraconis/M-Core/blob/5840816b873b179c074c4f2578a4f00bcabca19b/atk-kernel/ATK/ConcreteProofGraph.lean#L108) |
| `ATK.FinalRoot.raiz_de_produtores` | `theorem raiz_de_produtores {M : Models} (hP : PontesRestantes M) (hO : Produtores M) : Raiz M` | [atk-kernel/ATK/FinalRoot.lean:82](https://github.com/ShantiDraconis/M-Core/blob/4eec320de7ade9d0f22241ce13b0eb9182ed4f1b/atk-kernel/ATK/FinalRoot.lean#L82) |
| `ATK.FinalRoot.rota_contracao_morta` | `theorem rota_contracao_morta (h : PisoLog) : ¬ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, DN (2 * N) ≤ q * DN N` | [atk-kernel/ATK/FinalRoot.lean:133](https://github.com/ShantiDraconis/M-Core/blob/4eec320de7ade9d0f22241ce13b0eb9182ed4f1b/atk-kernel/ATK/FinalRoot.lean#L133) |

Composições novas em `FINAL_ROOT.lean`:

- `FINAL_ROOT.nonempty_iff_campos` ([atk-kernel/FINAL_ROOT/FINAL_ROOT.lean:102](FINAL_ROOT.lean#L102)): **Exatidão**: o `FINAL_ROOT` real é habitado exatamente quando os metadados valem e os 14 campos valem.
- `FINAL_ROOT.campo_nsB3` ([atk-kernel/FINAL_ROOT/FINAL_ROOT.lean:114](FINAL_ROOT.lean#L114)): Campo `nsB3` (ponte B3, critério de explosão da enstrofia no modelo genuíno).
- `FINAL_ROOT.campo_mordellWeil` ([atk-kernel/FINAL_ROOT/FINAL_ROOT.lean:119](FINAL_ROOT.lean#L119)): Campo `mordellWeil` (o posto de `E(ℚ)` é finito para toda curva elíptica sobre `ℚ`).
- `FINAL_ROOT.campos_de_residuo` ([atk-kernel/FINAL_ROOT/FINAL_ROOT.lean:127](FINAL_ROOT.lean#L127)): Os 12 campos fora de `ATK.ConcreteProofGraph.initial` bastam para os 14.
- `FINAL_ROOT.nonempty_iff_residuo` ([atk-kernel/FINAL_ROOT/FINAL_ROOT.lean:139](FINAL_ROOT.lean#L139)): **Resíduo exato**: o `FINAL_ROOT` real é habitado exatamente quando os metadados valem e os 12 campos restantes valem.
- `FINAL_ROOT.alvo_de_residuo` ([atk-kernel/FINAL_ROOT/FINAL_ROOT.lean:152](FINAL_ROOT.lean#L152)): **Fechamento condicional ao resíduo**: os 12 campos restantes dão o alvo real.
- `FINAL_ROOT.vazio_se_refutado` ([atk-kernel/FINAL_ROOT/FINAL_ROOT.lean:162](FINAL_ROOT.lean#L162)): **Refutação**: se os cinco enunciados reais não valem, o `FINAL_ROOT` real é vazio.

## Os 14 campos

| # | campo | enunciado Lean | registro | estado | OBL | SIG | CERT | leis | termo no kernel |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `rh` | `RH.produtor` | O1 | OPEN_MATH | [OBL-01](../../FINAL_ROOT/OBL-01.json) | [SIG-TERM-01](../../FINAL_ROOT/SIG-TERM-01.json) | [CERT-TERM-01](../../FINAL_ROOT/CERT-TERM-01.json) | 73 | aberto |
| 2 | `beal` | `Beal.produtor` | O2 | OPEN_MATH | [OBL-02](../../FINAL_ROOT/OBL-02.json) | [SIG-TERM-02](../../FINAL_ROOT/SIG-TERM-02.json) | [CERT-TERM-02](../../FINAL_ROOT/CERT-TERM-02.json) | 1 | aberto |
| 3 | `nsB3` | `NS.ponteB3 ATK.LigacaoNS.modeloNS` | B3 | VERIFIED | [OBL-03](../../FINAL_ROOT/OBL-03.json) | [SIG-TERM-03](../../FINAL_ROOT/SIG-TERM-03.json) | [CERT-TERM-03](../../FINAL_ROOT/CERT-TERM-03.json) | 0 | `ATK.NSCriterio.criterio` ([atk-kernel/ATK/NSCriterio.lean:228](../ATK/NSCriterio.lean#L228)) |
| 4 | `nsO3` | `NS.produtorO3 ATK.LigacaoNS.modeloNS` | O3 | OPEN_MATH | [OBL-04](../../FINAL_ROOT/OBL-04.json) | [SIG-TERM-04](../../FINAL_ROOT/SIG-TERM-04.json) | [CERT-TERM-04](../../FINAL_ROOT/CERT-TERM-04.json) | 1 | aberto |
| 5 | `pnp` | `PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT` | O4 | OPEN_MATH | [OBL-05](../../FINAL_ROOT/OBL-05.json) | [SIG-TERM-05](../../FINAL_ROOT/SIG-TERM-05.json) | [CERT-TERM-05](../../FINAL_ROOT/CERT-TERM-05.json) | 1 | aberto |
| 6 | `modularidade` | `ATK.LigacaoBSD.Modularidade` | sem_registro | — | [OBL-06](../../FINAL_ROOT/OBL-06.json) | [SIG-TERM-06](../../FINAL_ROOT/SIG-TERM-06.json) | [CERT-TERM-06](../../FINAL_ROOT/CERT-TERM-06.json) | 1 | aberto |
| 7 | `mordellWeil` | `ATK.LigacaoBSD.MordellWeil` | sem_registro | — | [OBL-07](../../FINAL_ROOT/OBL-07.json) | [SIG-TERM-07](../../FINAL_ROOT/SIG-TERM-07.json) | [CERT-TERM-07](../../FINAL_ROOT/CERT-TERM-07.json) | 0 | `ATK.MordellWeilGeral.mordellWeil` ([atk-kernel/ATK/MordellWeilGeral.lean:277](../ATK/MordellWeilGeral.lean#L277)) |
| 8 | `bsdB6` | `BSD.ponteB6 ATK.BSDRefinada.modeloCompleto` | B6 | PROOF_REQUIRED | [OBL-08](../../FINAL_ROOT/OBL-08.json) | [SIG-TERM-08](../../FINAL_ROOT/SIG-TERM-08.json) | [CERT-TERM-08](../../FINAL_ROOT/CERT-TERM-08.json) | 1 | aberto |
| 9 | `bsdO6` | `BSD.produtorO6 ATK.BSDRefinada.modeloCompleto` | O6 | OPEN_MATH | [OBL-09](../../FINAL_ROOT/OBL-09.json) | [SIG-TERM-09](../../FINAL_ROOT/SIG-TERM-09.json) | [CERT-TERM-09](../../FINAL_ROOT/CERT-TERM-09.json) | 1 | aberto |
| 10 | `bsdO7` | `BSD.produtorO7 ATK.BSDRefinada.modeloCompleto` | O7 | OPEN_MATH | [OBL-10](../../FINAL_ROOT/OBL-10.json) | [SIG-TERM-10](../../FINAL_ROOT/SIG-TERM-10.json) | [CERT-TERM-10](../../FINAL_ROOT/CERT-TERM-10.json) | 1 | aberto |
| 11 | `hodgeB5` | `Hodge.ponteB5 H` | B5 | PROOF_REQUIRED | [OBL-11](../../FINAL_ROOT/OBL-11.json) | [SIG-TERM-11](../../FINAL_ROOT/SIG-TERM-11.json) | [CERT-TERM-11](../../FINAL_ROOT/CERT-TERM-11.json) | 1 | aberto |
| 12 | `hodgeO5` | `Hodge.produtorO5 H` | O5 | OPEN_MATH | [OBL-12](../../FINAL_ROOT/OBL-12.json) | [SIG-TERM-12](../../FINAL_ROOT/SIG-TERM-12.json) | [CERT-TERM-12](../../FINAL_ROOT/CERT-TERM-12.json) | 1 | aberto |
| 13 | `ymB7` | `YM.ponteB7 Y` | B7 | PROOF_REQUIRED | [OBL-13](../../FINAL_ROOT/OBL-13.json) | [SIG-TERM-13](../../FINAL_ROOT/SIG-TERM-13.json) | [CERT-TERM-13](../../FINAL_ROOT/CERT-TERM-13.json) | 1 | aberto |
| 14 | `ymO8` | `YM.produtorO8 Y` | O8 | OPEN_MATH | [OBL-14](../../FINAL_ROOT/OBL-14.json) | [SIG-TERM-14](../../FINAL_ROOT/SIG-TERM-14.json) | [CERT-TERM-14](../../FINAL_ROOT/CERT-TERM-14.json) | 1 | aberto |

## Resultados incondicionais no kernel

| id | linha | enunciado | referência | evidência no kernel |
|---|---|---|---|---|
| `B1` | RH | `ATK.Conditional.Riemann.BaezDuarteCriterion` | Nyman 1950; Beurling 1955; Báez-Duarte 2003 | `ATK.ObligationsClosed.B1` ([atk-kernel/ATK/ObligationsClosed.lean:19](https://github.com/ShantiDraconis/M-Core/blob/3a58352477c73e43f0f78b09a3bdc4693b699332/atk-kernel/ATK/ObligationsClosed.lean#L19)) — propext, Classical.choice, Quot.sound; `ATK.BaezDuarteBridge.baezDuarteCriterion` ([atk-kernel/ATK/BaezDuarteBridge.lean:370](https://github.com/ShantiDraconis/M-Core/blob/ee04df26de379208e99160bcc268477dbb3164b8/atk-kernel/ATK/BaezDuarteBridge.lean#L370)) — propext, Classical.choice, Quot.sound |
| `B3` | NS | `ATK.Conditional.NavierStokes.EnstrophyBlowupCriterion ATK.LigacaoNS.modeloNS` | Leray 1934 + teoria local clássica | `ATK.ObligationsClosed.B3` ([atk-kernel/ATK/ObligationsClosed.lean:30](https://github.com/ShantiDraconis/M-Core/blob/3a58352477c73e43f0f78b09a3bdc4693b699332/atk-kernel/ATK/ObligationsClosed.lean#L30)) — propext, Classical.choice, Quot.sound; `ATK.NSCriterio.criterio` ([atk-kernel/ATK/NSCriterio.lean:228](https://github.com/ShantiDraconis/M-Core/blob/b4d87191ff2ee7f28fc76ae15a79faeced2ca7ec/atk-kernel/ATK/NSCriterio.lean#L228)) — propext, Classical.choice, Quot.sound |
| `B4` | PNP | `ATK.Conditional.PvsNP.CookLevin ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT` | Cook 1971; Levin 1973 — provada no kernel sobre o modelo genuíno da ligação L2 (ATK.ModeloPNP.modeloPNP): SAT ∈ NP (ATK.SATemNP.sat_em_NP) e toda L ∈ NP reduz a | `ATK.ObligationsClosed.B4` ([atk-kernel/ATK/ObligationsClosed.lean:25](https://github.com/ShantiDraconis/M-Core/blob/3a58352477c73e43f0f78b09a3bdc4693b699332/atk-kernel/ATK/ObligationsClosed.lean#L25)) — propext, Classical.choice, Quot.sound; `ATK.CookLevinNP.cookLevin` ([atk-kernel/ATK/CookLevinNP.lean:701](https://github.com/ShantiDraconis/M-Core/blob/bbc073e4846fb3c5b868a89ed88203d573a3aaeb/atk-kernel/ATK/CookLevinNP.lean#L701)) — propext, Classical.choice, Quot.sound |
| `L1` | NS | `ATK.LigacaoNS.modeloNS` | soluções suaves/fracas de NS em ℝ³ e enstrofia, a partir de objetos da Mathlib | `ATK.LigacaoNS.clayA_iff` ([atk-kernel/ATK/LigacaoNS.lean:117](https://github.com/ShantiDraconis/M-Core/blob/3b33861d1b22547dc6ed67f03fed185f16fccbab/atk-kernel/ATK/LigacaoNS.lean#L117)) — propext, Classical.choice, Quot.sound |
| `L2` | PNP | `ATK.ModeloPNP.modeloPNP` | classe NP, SAT e reduções de Karp sobre máquinas de Turing (a Mathlib tem TM2ComputableInPolyTime) | `ATK.ModeloPNP.fielL2` ([atk-kernel/ATK/ModeloPNP.lean:319](https://github.com/ShantiDraconis/M-Core/blob/1d0ad9e8ff6c84b233c85d52f85e0e7a6a724062/atk-kernel/ATK/ModeloPNP.lean#L319)) — propext, Classical.choice, Quot.sound; `ATK.ModeloPNP.fiel` ([atk-kernel/ATK/ModeloPNP.lean:316](https://github.com/ShantiDraconis/M-Core/blob/1d0ad9e8ff6c84b233c85d52f85e0e7a6a724062/atk-kernel/ATK/ModeloPNP.lean#L316)) — propext, Classical.choice, Quot.sound |
| `B9` | RH | `ATK.BohrLandau.TeoremaBohrLandau` | Bohr–Landau 1914; Titchmarsh, The Theory of the Riemann Zeta-Function, §9.15 | `ATK.ObligationsClosed.B9` ([atk-kernel/ATK/ObligationsClosed.lean:41](https://github.com/ShantiDraconis/M-Core/blob/3a58352477c73e43f0f78b09a3bdc4693b699332/atk-kernel/ATK/ObligationsClosed.lean#L41)) — propext, Classical.choice, Quot.sound; `ATK.BLProva.bohrLandau` ([atk-kernel/ATK/BLProva.lean:339](https://github.com/ShantiDraconis/M-Core/blob/3a58352477c73e43f0f78b09a3bdc4693b699332/atk-kernel/ATK/BLProva.lean#L339)) — propext, Classical.choice, Quot.sound |
| `mordellWeil` | BSD | `ATK.LigacaoBSD.MordellWeil` | Mordell 1922; Weil 1929 | `ATK.MordellWeilGeral.mordellWeil` ([atk-kernel/ATK/MordellWeilGeral.lean:277](https://github.com/ShantiDraconis/M-Core/blob/22f2eee9b83d4e074285b0410663ae5e444e05e5/atk-kernel/ATK/MordellWeilGeral.lean#L277)) |

## Fronteira de D_N (campo rh)

Módulo [`FronteiraDN.lean`](FronteiraDN.lean) (alvo `FINAL_ROOT_DN`). Normalização do kernel: D₁ = 1 − (1 − γ)²/(log 2π − γ). Nenhum resultado abaixo prova D_N → 0.

| nome | alvo no kernel | enunciado |
|---|---|---|
| `integral_fr_sq_0_1` | `ATK.GramExato.integral_Ioc_fr_sq` ([GramExato.lean:151](https://github.com/ShantiDraconis/M-Core/blob/5e4df70816ffa76d261d0b047ebf302319a07d29/atk-kernel/ATK/GramExato.lean#L151)) | `theorem integral_Ioc_fr_sq : ∫ x in Ioc (0 : ℝ) 1, fr x ^ 2 = Real.log (2 * π) - eulerMascheroniConstant - 1` |
| `integral_fr_sq_0_inf` | `ATK.GramExato.integral_Ioi_zero_fr_sq` ([GramExato.lean:194](https://github.com/ShantiDraconis/M-Core/blob/5e4df70816ffa76d261d0b047ebf302319a07d29/atk-kernel/ATK/GramExato.lean#L194)) | `theorem integral_Ioi_zero_fr_sq : ∫ t in Ioi (0 : ℝ), fr t ^ 2 = Real.log (2 * π) - eulerMascheroniConstant` |
| `log_dois_pi_menos_gamma_pos` | `ATK.GramExato.log_two_pi_sub_gamma_pos` ([GramExato.lean:212](https://github.com/ShantiDraconis/M-Core/blob/5e4df70816ffa76d261d0b047ebf302319a07d29/atk-kernel/ATK/GramExato.lean#L212)) | `theorem log_two_pi_sub_gamma_pos : 0 < Real.log (2 * π) - eulerMascheroniConstant` |
| `D_um` | `ATK.GramExato.DN_um` ([GramExato.lean:224](https://github.com/ShantiDraconis/M-Core/blob/5e4df70816ffa76d261d0b047ebf302319a07d29/atk-kernel/ATK/GramExato.lean#L224)) | `theorem DN_um : DN 1 = 1 - (1 - eulerMascheroniConstant) ^ 2 / (Real.log (2 * π) - eulerMascheroniConstant)` |
| `D_zero` | `ATK.RiemannFaithful.DN_zero_eq_one` ([RiemannFaithful.lean:157](https://github.com/ShantiDraconis/M-Core/blob/4ecea240e3abe62d7f314a216a7bb9a78854a5bb/atk-kernel/ATK/RiemannFaithful.lean#L157)) | `theorem DN_zero_eq_one : DN 0 = 1` |
| `limiar_reciproco` | `ATK.ZeroInfinityDuality.reciprocal_threshold` ([ZeroInfinityDuality.lean:5](https://github.com/ShantiDraconis/M-Core/blob/0877890f430729d41e841e63d42b4f37bc20905e/atk-kernel/ATK/ZeroInfinityDuality.lean#L5)) | `theorem reciprocal_threshold (d M : ℝ) (hd : 0 < d) (hM : 0 < M) : d < 1 / M ↔ M < 1 / d` |
| `dualidade_zero_infinito` | `ATK.ZeroInfinityDuality.bilateral` ([ZeroInfinityDuality.lean:9](https://github.com/ShantiDraconis/M-Core/blob/0877890f430729d41e841e63d42b4f37bc20905e/atk-kernel/ATK/ZeroInfinityDuality.lean#L9)) | `theorem bilateral (D : ℕ → ℝ) (hD : ∀ n, 0 < D n) : (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, D n < ε) ↔ (∀ M : ℝ, 0 < M → ∃ N : ℕ, ∀ n ≥ N, M < 1 / D n)` |
| `coexistencia` | `ATK.ZeroInfinityDuality.coexistence` ([ZeroInfinityDuality.lean:25](https://github.com/ShantiDraconis/M-Core/blob/0877890f430729d41e841e63d42b4f37bc20905e/atk-kernel/ATK/ZeroInfinityDuality.lean#L25)) | `theorem coexistence (x : ℝ) (hx : 0 ≤ x) : x / (1 + x) + 1 / (1 + x) = 1` |
| `incremento_inverso` | `(novo)` | `theorem incremento_inverso (D : ℕ → ℝ) (n : ℕ) (h0 : D n ≠ 0) (h1 : D (n + 1) ≠ 0) : 1 / D (n + 1) - 1 / D n = (D n - D (n + 1)) / (D n * D (n + 1))` |
| `telescopia_inversa` | `(novo)` | `theorem telescopia_inversa (D : ℕ → ℝ) (hD : ∀ n, D n ≠ 0) (N : ℕ) : 1 / D N = 1 / D 0 + ∑ n ∈ Finset.range N, (D n - D (n + 1)) / (D n * D (n + 1))` |
| `perda_passo` | `ATK.DiscreteLoss.step` ([DiscreteLoss.lean:4](https://github.com/ShantiDraconis/M-Core/blob/2cc37ae8740190908b856bf4b032780e37f26422/atk-kernel/ATK/DiscreteLoss.lean#L4)) | `theorem step (d e : ℝ) (hd : d ≠ 0) : e = d*(1-loss d e)` |
| `reconstrucao_multiplicativa` | `ATK.DiscreteLoss.product_reconstruction` ([DiscreteLoss.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2cc37ae8740190908b856bf4b032780e37f26422/atk-kernel/ATK/DiscreteLoss.lean#L7)) | `theorem product_reconstruction (D : ℕ → ℝ) (hp : ∀ n, D n ≠ 0) (N : ℕ) : D N = D 0 * ∏ n ∈ Finset.range N, (1-loss (D n) (D (n+1)))` |
| `perda_log_inferior` | `ATK.LogarithmicLoss.lower` ([LogarithmicLoss.lean:3](https://github.com/ShantiDraconis/M-Core/blob/44e2fe1b577cb02701b012ba2d766ead4ae8410d/atk-kernel/ATK/LogarithmicLoss.lean#L3)) | `theorem lower (d e : ℝ) (he : 0 < e) (hed : e ≤ d) : 1 - e/d ≤ Real.log (d/e)` |
| `perda_log_superior` | `ATK.LogarithmicLoss.upper` ([LogarithmicLoss.lean:10](https://github.com/ShantiDraconis/M-Core/blob/44e2fe1b577cb02701b012ba2d766ead4ae8410d/atk-kernel/ATK/LogarithmicLoss.lean#L10)) | `theorem upper (d e : ℝ) (he : 0 < e) (hed : e ≤ d) : Real.log (d/e) ≤ d/e - 1` |
| `telescopia_log` | `ATK.LogarithmicLoss.telescoping` ([LogarithmicLoss.lean:13](https://github.com/ShantiDraconis/M-Core/blob/44e2fe1b577cb02701b012ba2d766ead4ae8410d/atk-kernel/ATK/LogarithmicLoss.lean#L13)) | `theorem telescoping (D : ℕ → ℝ) (hp : ∀ n, 0 < D n) (N : ℕ) : (∑ n ∈ Finset.range N, Real.log (D n / D (n+1))) = Real.log (D 0 / D N)` |
| `dissipacao_simetrica_inferior` | `ATK.SymmetricDissipation.lower` ([SymmetricDissipation.lean:3](https://github.com/ShantiDraconis/M-Core/blob/eabeb73690ca8e2ae5ec6c81dff48e3a5ac7022f/atk-kernel/ATK/SymmetricDissipation.lean#L3)) | `theorem lower (d e : ℝ) (he : 0 < e) (h : e ≤ d) : (d-e)/d ≤ 2*(d-e)/(d+e)` |
| `dissipacao_simetrica_superior` | `ATK.SymmetricDissipation.upper` ([SymmetricDissipation.lean:8](https://github.com/ShantiDraconis/M-Core/blob/eabeb73690ca8e2ae5ec6c81dff48e3a5ac7022f/atk-kernel/ATK/SymmetricDissipation.lean#L8)) | `theorem upper (d e : ℝ) (he : 0 < e) (h : e ≤ d) : 2*(d-e)/(d+e) ≤ (d-e)/e` |
| `dissipacao_simetrica_reconstrucao` | `ATK.SymmetricDissipation.reconstruction` ([SymmetricDissipation.lean:12](https://github.com/ShantiDraconis/M-Core/blob/eabeb73690ca8e2ae5ec6c81dff48e3a5ac7022f/atk-kernel/ATK/SymmetricDissipation.lean#L12)) | `theorem reconstruction (d e : ℝ) (he : 0 < e) (h : e ≤ d) : e * (2 + 2*(d-e)/(d+e)) = d * (2 - 2*(d-e)/(d+e))` |
| `captura_quadratica` | `ATK.RHCaptureAlgebra.quadratic_capture` ([RHCaptureAlgebra.lean:6](https://github.com/ShantiDraconis/M-Core/blob/cca7747a077993e8e60fa91916567b4fae57fd96/atk-kernel/ATK/RHCaptureAlgebra.lean#L6)) | `theorem quadratic_capture (d b s y : ℝ) (hs : 0 < s) : d - b^2 / s ≤ d - 2*b*y + s*y^2` |
| `captura_quadratica_atingida` | `ATK.RHCaptureAlgebra.quadratic_capture_attained` ([RHCaptureAlgebra.lean:14](https://github.com/ShantiDraconis/M-Core/blob/cca7747a077993e8e60fa91916567b4fae57fd96/atk-kernel/ATK/RHCaptureAlgebra.lean#L14)) | `theorem quadratic_capture_attained (d b s : ℝ) (hs : 0 < s) : d - 2*b*(b/s) + s*(b/s)^2 = d - b^2/s` |
| `captura_relativa_passo` | `ATK.RHCaptureAlgebra.relative_capture_step` ([RHCaptureAlgebra.lean:19](https://github.com/ShantiDraconis/M-Core/blob/cca7747a077993e8e60fa91916567b4fae57fd96/atk-kernel/ATK/RHCaptureAlgebra.lean#L19)) | `theorem relative_capture_step (d a : ℝ) (hd : 0 ≤ d) : d * (1-a) ≤ d * Real.exp (-a)` |
| `captura_finita` | `ATK.RHCaptureAlgebra.finite_capture_bound` ([RHCaptureAlgebra.lean:26](https://github.com/ShantiDraconis/M-Core/blob/cca7747a077993e8e60fa91916567b4fae57fd96/atk-kernel/ATK/RHCaptureAlgebra.lean#L26)) | `theorem finite_capture_bound (d a : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (hstep : ∀ n, d (n+1) = d n * (1-a n)) (n : ℕ) : d n ≤ d 0 * Real.exp (- ∑ k ∈ Finset.range n, a k)` |
| `exclusao_de_piso_DN` | `ATK.RiemannConcrete.DN_relative_loss_bound` ([RiemannConcrete.lean:92](https://github.com/ShantiDraconis/M-Core/blob/ef2b1575824e0d3bead1178e5d066c1408286756/atk-kernel/ATK/RiemannConcrete.lean#L92)) | `theorem DN_relative_loss_bound (L : ℝ) (hL : 0 < L) (floor : ∀ n, L ≤ DN n) (N : ℕ) : L * (∑ n ∈ Finset.range N, (1 - DN (n+1) / DN n)) ≤ DN 0 - DN N` |
| `exclusao_de_piso` | `(novo)` | `theorem exclusao_de_piso (D : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (hD : ∀ k, L ≤ D k) (hmono : ∀ k, D (k + 1) ≤ D k) (n : ℕ) : ∑ k ∈ Finset.range n, (1 - D (k + 1) / D k) ≤ (D 0 - D n) / L` |
| `cauda` | `ATK.GramExato.cauda` ([GramExato.lean:266](https://github.com/ShantiDraconis/M-Core/blob/5e4df70816ffa76d261d0b047ebf302319a07d29/atk-kernel/ATK/GramExato.lean#L266)) | `theorem cauda (N : ℕ) : HasSum (fun k => DN (N + k) - DN (N + k + 1)) (DN N - ATK.DInfinito.dInf)` |
| `D_infinito_eq` | `ATK.GramExato.dInf_eq` ([GramExato.lean:281](https://github.com/ShantiDraconis/M-Core/blob/5e4df70816ffa76d261d0b047ebf302319a07d29/atk-kernel/ATK/GramExato.lean#L281)) | `theorem dInf_eq (N : ℕ) : ATK.DInfinito.dInf = DN N - ∑' k, (DN (N + k) - DN (N + k + 1))` |
| `tende_zero_iff_ganho` | `ATK.GramExato.tende_zero_iff_ganho` ([GramExato.lean:286](https://github.com/ShantiDraconis/M-Core/blob/5e4df70816ffa76d261d0b047ebf302319a07d29/atk-kernel/ATK/GramExato.lean#L286)) | `theorem tende_zero_iff_ganho (D : ℕ → ℝ) (hD : Antitone D) (h0 : ∀ N, 0 ≤ D N) : Tendsto D atTop (𝓝 0) ↔ ∀ ε > 0, ∃ δ > 0, ∀ N, ε ≤ D N → ∃ M > N, D M ≤ D N - δ` |
| `ganho_estrito_nao_basta` | `ATK.GramExato.ganho_estrito_nao_basta` ([GramExato.lean:322](https://github.com/ShantiDraconis/M-Core/blob/5e4df70816ffa76d261d0b047ebf302319a07d29/atk-kernel/ATK/GramExato.lean#L322)) | `theorem ganho_estrito_nao_basta : let D : ℕ → ℝ` |
| `GanhoLimiar` | `ATK.RHThresholdGain.ThresholdGain` ([RHThresholdGain.lean:7](https://github.com/ShantiDraconis/M-Core/blob/cca7747a077993e8e60fa91916567b4fae57fd96/atk-kernel/ATK/RHThresholdGain.lean#L7)) | `def ThresholdGain : Prop` |
| `ganho_iff_zero` | `ATK.RHThresholdGain.gain_iff_zero` ([RHThresholdGain.lean:10](https://github.com/ShantiDraconis/M-Core/blob/cca7747a077993e8e60fa91916567b4fae57fd96/atk-kernel/ATK/RHThresholdGain.lean#L10)) | `theorem gain_iff_zero : ThresholdGain ↔ Tendsto DN atTop (𝓝 0)` |
| `rh_de_ganho` | `ATK.RHThresholdGain.rh_of_gain` ([RHThresholdGain.lean:13](https://github.com/ShantiDraconis/M-Core/blob/cca7747a077993e8e60fa91916567b4fae57fd96/atk-kernel/ATK/RHThresholdGain.lean#L13)) | `theorem rh_of_gain (h : ThresholdGain) : RiemannHypothesis` |
| `ganho_iff_dissipacao` | `ATK.RHThresholdGain.gain_iff_dissipation` ([RHThresholdGain.lean:17](https://github.com/ShantiDraconis/M-Core/blob/cca7747a077993e8e60fa91916567b4fae57fd96/atk-kernel/ATK/RHThresholdGain.lean#L17)) | `theorem gain_iff_dissipation : ThresholdGain ↔ HasSum (fun n => DN n - DN (n+1)) (DN 0)` |
| `tende_zero_de_captura_divergente` | `ATK.RHCaptureAsymptotic.tendsto_of_divergent_capture` ([RHCaptureAsymptotic.lean:9](https://github.com/ShantiDraconis/M-Core/blob/5840816b873b179c074c4f2578a4f00bcabca19b/atk-kernel/ATK/RHCaptureAsymptotic.lean#L9)) | `theorem tendsto_of_divergent_capture (d a : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (hstep : ∀ n, d (n+1) = d n * (1-a n)) (hdiv : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k) atTop atTop) : Tendsto d atTop (𝓝 0)` |
| `passo_relativo_concreto` | `ATK.RHCaptureAsymptotic.concrete_relative_step` ([RHCaptureAsymptotic.lean:23](https://github.com/ShantiDraconis/M-Core/blob/5840816b873b179c074c4f2578a4f00bcabca19b/atk-kernel/ATK/RHCaptureAsymptotic.lean#L23)) | `theorem concrete_relative_step (N : ℕ → ℕ) (hpos : ∀ j, 0 < ATK.Conditional.Riemann.DN (N j)) (j : ℕ) : ATK.Conditional.Riemann.DN (N (j+1)) = ATK.Conditional.Riemann.DN (N j) * (1 - (ATK.Conditional.Riemann.DN (N j) - ATK.Conditional.Riemann.DN (N (j+1))) / A` |
| `contracao_impossivel` | `ATK.ContracaoDN.contracao_impossivel` ([ContracaoDN.lean:118](https://github.com/ShantiDraconis/M-Core/blob/bbfd32b16d12d328c6ba6429cbca461f6a254756/atk-kernel/ATK/ContracaoDN.lean#L118)) | `theorem contracao_impossivel (h : PisoLog) : ¬ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, DN (2 * N) ≤ q * DN N` |
| `amostra_finita_nao_decide` | `ATK.ContracaoDN.amostra_finita_nao_decide` ([ContracaoDN.lean:126](https://github.com/ShantiDraconis/M-Core/blob/bbfd32b16d12d328c6ba6429cbca461f6a254756/atk-kernel/ATK/ContracaoDN.lean#L126)) | `theorem amostra_finita_nao_decide (d : ℕ → ℝ) (N : ℕ) (hd : ∀ m n, m ≤ n → n ≤ N → d n ≤ d m) (hpos : 0 < d N) : (∃ f : ℕ → ℝ, Antitone f ∧ (∀ n, 0 ≤ f n) ∧ (∀ n ≤ N, f n = d n) ∧ Tendsto f atTop (𝓝 0)) ∧ (∃ g : ℕ → ℝ, Antitone g ∧ (∀ n, 0 ≤ g n) ∧ (∀ n ≤ N, g` |
| `contracao_impossivel_incondicional` | `ATK.ZeroClasses.BDSemPotencia.contracao_impossivel_incond` ([BDSemPotencia.lean:77](https://github.com/ShantiDraconis/M-Core/blob/c8e5cc1ddc5d94fc86a87b99982a50393f768f33/atk-kernel/ATK/ZeroClasses/BDSemPotencia.lean#L77)) | `theorem contracao_impossivel_incond : ¬ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, DN (2 * N) ≤ q * DN N` |
| `sem_lei_de_potencia` | `ATK.ZeroClasses.BDSemPotencia.DN_sem_potencia` ([BDSemPotencia.lean:61](https://github.com/ShantiDraconis/M-Core/blob/c8e5cc1ddc5d94fc86a87b99982a50393f768f33/atk-kernel/ATK/ZeroClasses/BDSemPotencia.lean#L61)) | `theorem DN_sem_potencia {δ : ℝ} (hδ : 0 < δ) : ¬ ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → DN N ≤ K * (N : ℝ) ^ (-δ)` |
| `sem_expansao_em_potencias` | `(novo)` | `theorem sem_expansao_em_potencias (C : ℝ) : ¬ ∀ N : ℕ, 1 ≤ N → ATK.Conditional.Riemann.DN N ≤ C / (N : ℝ)` |
| `ordem_potencia_nula` | `(novo)` | `theorem ordem_potencia_nula : ¬ ∃ lam : ℝ, 0 < lam ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ATK.Conditional.Riemann.DN (2 * N) ≤ (2 : ℝ) ^ (-lam) * ATK.Conditional.Riemann.DN N` |
| `iteracao_quadrado` | `ATK.ContracaoMultiescala.iter_quadrado` ([ContracaoMultiescala.lean:32](https://github.com/ShantiDraconis/M-Core/blob/61381e0cc2bd6e98937149f9592f544f6a17bbde/atk-kernel/ATK/ContracaoMultiescala.lean#L32)) | `theorem iter_quadrado {D : ℕ → ℝ} {q : ℝ} {N₀ : ℕ} (hc : ∀ N ≥ N₀, D (N ^ 2) ≤ q * D N) (hq0 : 0 ≤ q) {M : ℕ} (hM : N₀ ≤ M) (k : ℕ) : D (M ^ (2 ^ k)) ≤ q ^ k * D M` |
| `tende_zero_de_quadrado` | `ATK.ContracaoMultiescala.tendsto_zero_de_quadrado` ([ContracaoMultiescala.lean:44](https://github.com/ShantiDraconis/M-Core/blob/61381e0cc2bd6e98937149f9592f544f6a17bbde/atk-kernel/ATK/ContracaoMultiescala.lean#L44)) | `theorem tendsto_zero_de_quadrado {D : ℕ → ℝ} (hD : Antitone D) (h0 : ∀ n, 0 ≤ D n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N₀ : ℕ} (hc : ∀ N ≥ N₀, D (N ^ 2) ≤ q * D N) : Tendsto D atTop (𝓝 0)` |
| `rh_de_contracao_quadrado` | `ATK.ContracaoMultiescala.riemann_de_contracao_quadrado` ([ContracaoMultiescala.lean:58](https://github.com/ShantiDraconis/M-Core/blob/61381e0cc2bd6e98937149f9592f544f6a17bbde/atk-kernel/ATK/ContracaoMultiescala.lean#L58)) | `theorem riemann_de_contracao_quadrado {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N₀ : ℕ} (hc : ∀ N ≥ N₀, DN (N ^ 2) ≤ q * DN N) : RiemannHypothesis` |
| `quadrado_exige_meio` | `ATK.ContracaoMultiescala.quadrado_exige_meio` ([ContracaoMultiescala.lean:90](https://github.com/ShantiDraconis/M-Core/blob/61381e0cc2bd6e98937149f9592f544f6a17bbde/atk-kernel/ATK/ContracaoMultiescala.lean#L90)) | `theorem quadrado_exige_meio {D : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {N₁ : ℕ} (hpiso : ∀ N ≥ N₁, c / Real.log ((N : ℝ) + 2) ≤ D N) {q : ℝ} (hq0 : 0 ≤ q) {N₀ : ℕ} (hcon : ∀ N ≥ N₀, D (N ^ 2) ≤ q * D N) : 1 / 2 ≤ q` |
| `rh_de_inf_zero` | `ATK.BaezDuarteBridge.riemann_of_iInf_zero` ([BaezDuarteBridge.lean:374](https://github.com/ShantiDraconis/M-Core/blob/ee04df26de379208e99160bcc268477dbb3164b8/atk-kernel/ATK/BaezDuarteBridge.lean#L374)) | `theorem riemann_of_iInf_zero (h : ⨅ N, DN N = 0) : RiemannHypothesis` |
| `rh_de_cota_log` | `ATK.BaezDuarteBridge.riemann_of_uniformLogBound` ([BaezDuarteBridge.lean:384](https://github.com/ShantiDraconis/M-Core/blob/ee04df26de379208e99160bcc268477dbb3164b8/atk-kernel/ATK/BaezDuarteBridge.lean#L384)) | `theorem riemann_of_uniformLogBound (h : UniformLogBound) : RiemannHypothesis` |
| `rh_de_perda_relativa_ilimitada` | `ATK.BaezDuarteBridge.riemann_of_unbounded_relative_loss` ([BaezDuarteBridge.lean:389](https://github.com/ShantiDraconis/M-Core/blob/ee04df26de379208e99160bcc268477dbb3164b8/atk-kernel/ATK/BaezDuarteBridge.lean#L389)) | `theorem riemann_of_unbounded_relative_loss (h : ∀ B : ℝ, ∃ N : ℕ, B < ∑ n ∈ Finset.range N, (1 - DN (n+1) / DN n)) : RiemannHypothesis` |
| `rh_de_contracao` | `ATK.ContracaoDN.riemann_de_contracao` ([ContracaoDN.lean:56](https://github.com/ShantiDraconis/M-Core/blob/bbfd32b16d12d328c6ba6429cbca461f6a254756/atk-kernel/ATK/ContracaoDN.lean#L56)) | `theorem riemann_de_contracao {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N₀ : ℕ} (hc : ∀ N ≥ N₀, DN (2 * N) ≤ q * DN N) : RiemannHypothesis` |
| `tende_zero_iff_D_infinito` | `ATK.DInfinito.dInf_eq_zero_iff` ([DInfinito.lean:36](https://github.com/ShantiDraconis/M-Core/blob/72892011d9881c508dc51fcfe9676c7bacdcc044/atk-kernel/ATK/DInfinito.lean#L36)) | `theorem dInf_eq_zero_iff : Tendsto DN atTop (𝓝 0) ↔ dInf = 0` |
| `rh_de_D_infinito` | `ATK.DInfinito.rh_of_dInf_eq_zero` ([DInfinito.lean:50](https://github.com/ShantiDraconis/M-Core/blob/72892011d9881c508dc51fcfe9676c7bacdcc044/atk-kernel/ATK/DInfinito.lean#L50)) | `theorem rh_of_dInf_eq_zero (h : dInf = 0) : RiemannHypothesis` |

Números de `atk-kernel/numerics/dn_N1500_prec45.csv` (atk-kernel/numerics/run_dn.py (nb_gram.residuals; Decimal, 45 dígitos)), recalculados com 50 dígitos; ponto flutuante de alta precisão; sem intervalo certificado; não decide o limite (ATK.ContracaoDN.amostra_finita_nao_decide).

- D₁: forma fechada 0.858212051395510884669960242956 · CSV 0.858212051395510884669960242956 · diferença 2.24e-47
- G₁₁ = s₁ = 1.260661401507812622954147 = log 2π − γ (diferença 1.13e-44); u₁² = 0.178746594004652953105352 = (1 − γ)²
- Monotonia: 0 violações; pivôs de Schur positivos (mínimo 1.791584196e-6)
- ∑_{N=2}^{1500} u_N²/s_N = 0.85196792691011545596; alvo (D_N → 0): D₁ = 0.85821205139551088467
- D_1500·ln(N+2) = 0.04567297844; 2 + γ − ln 4π = 0.0461914179322421 (evidência, não prova)

| N | D_N | T_N | Φ_N | 1 − D_N | D_N ln(N+2) |
|---|---|---|---|---|---|
| 1 | 0.85821205139551088467 | 1.16521318755 | 0.0 | 0.141787948604 | 0.9428423059 |
| 2 | 0.28996457374220273181 | 3.44869715322 | 1.08509245909 | 0.710035426258 | 0.4019762535 |
| 3 | 0.093837228496983291904 | 10.6567512278 | 2.21328954554 | 0.906162771503 | 0.1510251931 |
| 4 | 0.065128868659900249571 | 15.354174279 | 2.57848331318 | 0.93487113134 | 0.1166952671 |
| 8 | 0.024161421585896685023 | 41.38829317 | 3.57009400329 | 0.975838578414 | 0.05563372917 |
| 16 | 0.017894023476969435099 | 55.8845807533 | 3.87038444197 | 0.982105976523 | 0.05172038009 |
| 32 | 0.014051943699529859836 | 71.1645322087 | 4.11209048729 | 0.9859480563 | 0.04955221956 |
| 64 | 0.011376040299673658147 | 87.9040486547 | 4.32334179953 | 0.9886239597 | 0.04766168119 |
| 128 | 0.00965854927811190991 | 103.535217475 | 4.4870077564 | 0.990341450722 | 0.04701332135 |
| 256 | 0.0082337162772610214416 | 121.451840982 | 4.64661374981 | 0.991766283723 | 0.04572149372 |
| 512 | 0.0073865078303601267591 | 135.381972505 | 4.75519614523 | 0.99261349217 | 0.04610823103 |
| 1024 | 0.0065287204961047881373 | 153.169369189 | 4.87864023342 | 0.993471279504 | 0.04526638102 |
| 1500 | 0.0062441244853954287071 | 160.150554708 | 4.92321027584 | 0.993755875515 | 0.04567297844 |

| k | 2^k | E_k | β_k | (k+2)β_k | ∑_{j<k} β_j |
|---|---|---|---|---|---|
| 0 | 1 | 0.85821205139551088467 | 0.662129454753 | 1.3242589 | 0.0 |
| 1 | 2 | 0.28996457374220273181 | 0.77539025606 | 2.3261708 | 0.662129454753 |
| 2 | 4 | 0.065128868659900249571 | 0.629021322141 | 2.5160853 | 1.43751971081 |
| 3 | 8 | 0.024161421585896685023 | 0.259396910345 | 1.2969846 | 2.06654103295 |
| 4 | 16 | 0.017894023476969435099 | 0.214713017583 | 1.2882781 | 2.3259379433 |
| 5 | 32 | 0.014051943699529859836 | 0.190429413686 | 1.3330059 | 2.54065096088 |
| 6 | 64 | 0.011376040299673658147 | 0.150974414323 | 1.2077953 | 2.73108037457 |
| 7 | 128 | 0.00965854927811190991 | 0.147520394608 | 1.3276836 | 2.88205478889 |
| 8 | 256 | 0.0082337162772610214416 | 0.102895025572 | 1.0289503 | 3.0295751835 |
| 9 | 512 | 0.0073865078303601267591 | 0.116128941302 | 1.2774184 | 3.13247020907 |
| 10 | 1024 | 0.0065287204961047881373 | — | — | 3.24859915037 |

- Minorante harmônica por passo: vale em 35 de 1500 passos; primeira falha em n = 0.
- Minorante diádica: (k+2)β_k ∈ [1.0289503, 2.5160853] para k ≤ 9; compatível com β_k ≥ c/(k+2), c≈1, nos dados finitos; com c = 1 equivale a D_{2^m} ≤ D_1/(m+1), a forma diádica da cota logarítmica O1 (aberta).

### Teste das propostas: expansão em potências e sistema bilateral

Proposta: D(x) = c₀ + c₁/x + c₂/x² + … e o sistema lim[D(t²) − t²D'(t²)] = 0, lim[D(t⁻²) − t⁻²D'(t⁻²)] = 0.

- ATK.ZeroClasses.BDSemPotencia.DN_sem_potencia: D_N não é O(N^{−δ}) para δ > 0 (sem hipótese)
- FINAL_ROOT.FronteiraDN.sem_expansao_em_potencias: não existe C com D_N ≤ C/N para todo N ≥ 1
- **Conclusão formal**: com c₀ = 0 a expansão daria D_N = O(1/N), excluído pelo kernel; com c₀ > 0, D_N → c₀ > 0 e RH falharia pela ponte. A expansão em potências de 1/x não é compatível com D_N → 0.

| N | D_N | N·D_N | D_N·ln N | N(D_N − D_{N+1}) | D_N + N(D_N − D_{N+1}) |
|---|---|---|---|---|---|
| 10 | 0.02377186556 | 0.23771866 | 0.054736743 | 0.03327421 | 0.057046075 |
| 50 | 0.01186904887 | 0.59345244 | 0.046431992 | 0.0018357937 | 0.013704843 |
| 100 | 0.0101887625 | 1.0188763 | 0.046920985 | 0.0053140145 | 0.015502777 |
| 200 | 0.008920725383 | 1.7841451 | 0.047264834 | 0.015529197 | 0.024449923 |
| 500 | 0.007419858012 | 3.709929 | 0.04611151 | 0.001642629 | 0.009062487 |
| 1000 | 0.00655596393 | 6.5559639 | 0.045286994 | 0.0031546917 | 0.0097106556 |
| 1499 | 0.006244258426 | 9.3601434 | 0.045661474 | 0.00020077727 | 0.0064450357 |

- Ajuste potências: c₀ = 0.0055856369, c₁ = 1.0532033, c₂ = -89.611238 (erro máx. 0.000309); ajuste log: a = 0.042930188, b = 0.016884298 (erro máx. 0.000217).
- Extrapolação [200, 800] → N = 1500: real 0.006244124485, potências 0.006194044155, log 0.006119967907. os dois ajustes têm erro máximo da mesma ordem neste intervalo; os dados finitos não discriminam (amostra_finita_nao_decide). N·D_N cresce sem parar e D_N·ln N fica perto de 0,046; os incrementos N(D_N − D_{N+1}) oscilam, então a derivada de uma extensão diferenciável não é determinada pelos dados.
- primeira equação: para extensão com x·D'(x) → 0 equivale a D → 0 (reescrita da obrigação aberta)
- segunda equação: D só existe para N ≥ 0 (D₀ = 1); qualquer extensão contínua em 0 dá limite D(0) = 1 ≠ 0, então ela é falsa
- t^{−a}·t^{b} = t^{b−a}, derivadas de t^{±a} e (1 − x d/dx)x^{−j} = (j+1)x^{−j}: corretas, elementares, sem efeito sobre D_N
- d^k t^a / d^k t^b = a!(b−k)!/(b!(a−k)!) · t^{a−b}: correto; o expoente a − b é invariante; não toca D_N
- R_r(t) = D_{⌊t^r⌋} → D_∞ e 0 ≤ R_8 ≤ R_4 ≤ R_2 ≤ R_1 ≤ 1 (t ≥ 1): corretos; a soma telescópica entre escalas = D_{⌊t⌋} − D_∞ exige t > 1 (com t = 1 todos os termos são D_1 e a soma é 0)
- ∑ α_k = +∞ ⇒ D_∞ = 0 é a captura divergente já no kernel; a forma uniforme D_{N²} ≤ q·D_N está em ATK.ContracaoMultiescala (q < 1 ⇒ RH; piso log ⇒ q ≥ 1/2) e continua aberta
- não há módulo ou arquivo ClosureCalculus no repositório M-Core (busca por nome e por texto)

### Parâmetros de ordem do resíduo concreto

Modelo D ≍ N^(−p) (log N)^(−q); Λ_n = log(D_n/D_{n+1}) / log((n+1)/n); telescopia exata log(D_1/D_N) = ∑ Λ_n log((n+1)/n).

- **p = 0 (liminf)**: FINAL_ROOT.FronteiraDN.ordem_potencia_nula: não existe λ > 0 com D_{2N} ≤ 2^(−λ) D_N a partir de N₀ (sem hipótese). Dados log₂(D_N/D_2N): N=2: 2.1545, N=5: 0.60281, N=10: 0.52648, N=25: 0.38693, N=50: 0.22023, N=100: 0.19175, N=200: 0.21085, N=375: 0.21341, N=750: 0.10732; média de Λ_n em [750, 1499] = 0.11079.
- **q**: desconhecido: q > 0 eventual ⇒ D_N → 0 ⇒ RH (riemann_de_contracao_quadrado); q ≤ 1 sob o piso de Burnol (quadrado_exige_meio); sob RH, D_N ~ (2 + γ − ln 4π)/ln N dá q = 1. Dados log₂(D_N/D_N²): N=5: 1.2179, N=10: 1.2223, N=15: 1.1207, N=20: 1.0984, N=25: 1.1404, N=30: 1.1257, N=35: 1.0562, N=38: 1.0522 (faixa N ≥ 10: 1.0335 a 1.2223).
- Fonte externa: `atk-kernel/FINAL_ROOT/dependencies/classical-logarithmic-order.md` @ 8616aa66de — branch fora do main; 7 linhas de análise correta; aqui o parâmetro p do D_N concreto fica determinado pelo kernel.

### Destinos dos limites com zeros e infinitos parametrizados

Parametrização 0_a = t^(−a), ∞_a = t^a, t → +∞; extensão D(x) = D_{⌊x⌋} (a extensão em degraus da sequência antítona; não exige derivada).

| forma | x(t) | destino | lim D(x) | equação lim D = 0 |
|---|---|---|---|---|
| 0₁/∞₁ | t^(−2) | 0⁺ | D_0 = 1 (exato, ATK.RiemannFaithful.DN_zero_eq_one) | FALSA: o limite é 1, não 0 |
| ∞₁/0₁ | t^2 | ∞ | D_∞ (desconhecido; 0 ≤ D_∞ ≤ D_1500 = 0.0062441244854) | ABERTA: equivale a D_N → 0, logo a RH pela ponte |
| ∞₁/∞₂ | t^(−1) | 0⁺ | D_0 = 1 (exato, ATK.RiemannFaithful.DN_zero_eq_one) | FALSA: o limite é 1, não 0 |
| 0₁/0₂ | t | ∞ | D_∞ (desconhecido; 0 ≤ D_∞ ≤ D_1500 = 0.0062441244854) | ABERTA: equivale a D_N → 0, logo a RH pela ponte |
| 0₁·∞₁ | 1 (exato) | 1 | D_1 = 1 − (1−γ)²/(log 2π − γ) = 0.858212051395510884669960242956 (exato, ATK.GramExato.DN_um) | FALSA: o limite é D_1 ≠ 0 |
| ∞₁^(0₁) | t^(1/t) | 1⁺ | D_1 = 1 − (1−γ)²/(log 2π − γ) = 0.858212051395510884669960242956 (exato, ATK.GramExato.DN_um) | FALSA: o limite é D_1 ≠ 0 |
| 0₁^(∞₁) | t^(−t) | 0⁺ | D_0 = 1 (exato, ATK.RiemannFaithful.DN_zero_eq_one) | FALSA: o limite é 1, não 0 |
| √∞₁ | t^(1/2) | ∞ | D_∞ (desconhecido; 0 ≤ D_∞ ≤ D_1500 = 0.0062441244854) | ABERTA: equivale a D_N → 0, logo a RH pela ponte |
| ∞₁·∞₁ | t^2 | ∞ | D_∞ (desconhecido; 0 ≤ D_∞ ≤ D_1500 = 0.0062441244854) | ABERTA: equivale a D_N → 0, logo a RH pela ponte |
| ∞₁! | Γ(t+1) | ∞ | D_∞ (desconhecido; 0 ≤ D_∞ ≤ D_1500 = 0.0062441244854) | ABERTA: equivale a D_N → 0, logo a RH pela ponte |
| 0₁^(0₁) | t^(−1/t) | 1⁻ | D_0 = 1 (exato, ATK.RiemannFaithful.DN_zero_eq_one) | FALSA: o limite é 1, não 0 |

- ∞_a/∞_b = t^(a−b): a < b → 0⁺ (D_0 = 1); a = b → 1 (D_1); a > b → ∞ (D_∞)
- na extensão em degraus D'(x) = 0 fora dos inteiros: a derivada não carrega informação; ela está nos saltos D_N − D_{N+1} = u_N²/s_N. x' → 0 também não determina o destino (x = √t: x → ∞ e x' → 0).
- das 11 formas, 6 dão equações falsas (limite D_0 = 1 ou D_1 = 0,8582…) e 5 levam ao destino ∞ e reproduzem a obrigação aberta D_∞ = 0; nenhuma substituição de zeros e infinitos determina D_∞.

### Escala do quadrado (ATK.ContracaoMultiescala (riemann_de_contracao_quadrado, quadrado_exige_meio))

D_{N²}/D_N para N = 2..38: entre 0.22461 e 0.488543 (N ≥ 10: 0.428606 a 0.488525). a janela aberta é 1/2 ≤ q < 1; com D_N ~ C₀/ln N a razão tende a 1/2. Dados finitos não decidem (amostra_finita_nao_decide).

| t | N = t, t², t⁴, … | α_k |
|---|---|---|
| 2 | 2, 4, 16, 256 | 0.77539, 0.725252, 0.539862 |
| 3 | 3, 9, 81 | 0.744079, 0.544096 |
| 5 | 5, 25, 625 | 0.570102, 0.546354 |
| 6 | 6, 36, 1296 | 0.634452, 0.516741 |
| 7 | 7, 49 | 0.511457 |

Correções ao texto externo:

- D₁ = 0,3142575… é a normalização em (0,1) (denominador log 2π − γ − 1); o D_N do kernel tem D₁ = 0.858212051396 (ATK.GramExato.DN_um), e o CSV concorda até 2.2e-47.
- A tabela D₂ = 0,173…, D₆₄ = 0,0112… não veio de execução registrada (o próprio texto o admite); os valores do repositório são D₂ = 0.289964573742, D₆₄ = 0.0113760402997.
- Na normalização do kernel, D_N → 0 ⟺ ∑_{N≥2} u_N²/s_N = D₁ = 0.858212051396 (equivalentemente ∑_{N≥1} = 1); até N = 1500 a soma vale 0.85196792691.
- A hipótese de from_minorant com a_n = 1/(n+2) falha em n = 0 e só vale em 35 de 1500 passos: a minorante harmônica por passo não serve para o D_N concreto.
- RH ⟺ ∑ β_k = +∞ (diádico) é correto, mas é reescrita da obrigação aberta: a forma por passo já está no kernel (ATK.BaezDuarteBridge.riemann_of_unbounded_relative_loss) e a recíproca exige NecessidadeRH.

## Divergências de parâmetro (correção exata proposta, não aplicada)

- `rh`: `convergencia.py` usa `O1`, `registro_unico.py` usa `O1m`.
- `nsB3`: OBL-03 ainda `HISTORICAL_CERTIFICATE_RECOVERED`; termo atual `ATK.NSCriterio.criterio`.
- `modularidade`: `convergencia.py` usa `sem_registro`, `registro_unico.py` usa `Mod`.
- `mordellWeil`: `convergencia.py` usa `sem_registro`, `registro_unico.py` usa `MW`.
- `mordellWeil`: termo `ATK.MordellWeilGeral.mordellWeil` no kernel ([atk-kernel/ATK/MordellWeilGeral.lean:277](../ATK/MordellWeilGeral.lean#L277)), obrigação `MW` em `PROOF_REQUIRED`. Correção: atk-kernel/scripts/obligations.json: acrescentar {"id": "MW", "status": "PROVADA_NO_KERNEL", "proof_theorem": "ATK.MordellWeilGeral.mordellWeil"}; atk-kernel/mcnf/convergencia.py lacunas14: (None, "mordellWeil") → ("MW", "mordellWeil"); atk-kernel/audits/auditoria_axiomas.tsv: linha TEOREMA OK ATK.MordellWeilGeral.mordellWeil com o #print axioms observado; efeito esperado: FINAL_ROOT_real passa de 1/14 a 2/14.
- `mordellWeil`: OBL-07 ainda `HISTORICAL_CERTIFICATE_RECOVERED`; termo atual `ATK.MordellWeilGeral.mordellWeil`.

## Detalhe por campo

### 1. `rh` — `RH.produtor`

- Registro `O1` (OPEN_MATH): ∃K ∀N, D_N ≤ K/log(N+2) — mais forte que RH
- Dependências: B1, O1m, B9, B10; parâmetros: Fronteira.RodgersTao, Fronteira.RH_iff_Lambda, Fronteira.deBruijnNewman = 0, PlattTrudgian2021, JanelaArb2026
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.Riemann.UniformLogBound` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-01 (RH, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-01-P01: `EXCLUDED_EXTERNAL_PROOF_BY_USER_POLICY` — `_root_.riemannHypothesis`
- Premissa OBL-01-P02: `OPEN_CORE` — `∃ K : ℝ, ∀ N : ℕ, DN N ≤ K / Real.log ((N : ℝ) + 2)`
- **Termo no kernel**: nenhum (resíduo)

### 2. `beal` — `Beal.produtor`

- Registro `O2` (OPEN_MATH): Exclusão residual (mdc(x,y,z) sem fator 3 nem 4), equivalente a Beal sem hipóteses: ATK.BealCompleto.beal_incondicional. Mesmo produtor de terminal_gates.json e de terminal-templates/Beal.lean.tpl.
- Dependências: B2, B8; parâmetros: BealConjecture, ExclusaoResidualDescida, FirstRealOpenMath, produtor, GCDLowerBoundSmallExponents
- Certificado exigido: teorema sem hipóteses `ATK.BealFermatDescent.ExclusaoResidualDescida` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-02 (Beal, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-02-P01: `OPEN_CORE` — `Exclude all coprime solutions in the residual descent domain; partial Fermat/Darmon–Merel branches do not cover the full residual.`; fonte [M-Core@b669daf786:atk-kernel/ATK/Termos.lean:76](https://github.com/ShantiDraconis/M-Core/blob/b669daf786a696bdc017c74639a42494a2fdc765/atk-kernel/ATK/Termos.lean#L76)
- **Termo no kernel**: nenhum (resíduo)

### 3. `nsB3` — `NS.ponteB3 ATK.LigacaoNS.modeloNS`

- Registro `B3` (VERIFIED): Leray 1934 + teoria local clássica
- Dependências: O3, L1; parâmetros: —
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.NavierStokes.EnstrophyBlowupCriterion ATK.LigacaoNS.modeloNS` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-03 (NS-B3, `HISTORICAL_CERTIFICATE_RECOVERED`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-03-P01: `HISTORICAL_TYPE_AND_AXIOM_AUDIT_PASS`; fonte [M-Core@353b3fe2b5:docs/FINAL_ROOT_CERTIFICATES_BRIDGES_020.json](https://github.com/ShantiDraconis/M-Core/blob/353b3fe2b5fad2ad9bfe1c58b48991d3099b2d43/docs/FINAL_ROOT_CERTIFICATES_BRIDGES_020.json)
- Premissa OBL-03-P02: `CURRENT_DEPENDENCY_REUSE_PENDING`; fonte [M-Core@353b3fe2b5:docs/FINAL_ROOT_CERTIFICATES_BRIDGES_020.json](https://github.com/ShantiDraconis/M-Core/blob/353b3fe2b5fad2ad9bfe1c58b48991d3099b2d43/docs/FINAL_ROOT_CERTIFICATES_BRIDGES_020.json)
- Cadeia certificada (histórica): `ATK.NSCriterio.criterio` em [atk-kernel/ATK/NSCriterio.lean:228@976198e0b4](https://github.com/ShantiDraconis/M-Core/blob/976198e0b42d1e9ec7c6fb1fb364dc777adfdc53/atk-kernel/ATK/NSCriterio.lean#L228); axiomas propext, Classical.choice, Quot.sound; `CERTIFIED_AT_HISTORICAL_PIN_CURRENT_REUSE_PENDING`
- **Termo no kernel**: `ATK.NSCriterio.criterio` ([atk-kernel/ATK/NSCriterio.lean:228](../ATK/NSCriterio.lean#L228)) → `FINAL_ROOT.campo_nsB3`

### 4. `nsO3` — `NS.produtorO3 ATK.LigacaoNS.modeloNS`

- Registro `O3` (OPEN_MATH): cota a priori da enstrofia — a rota G5 do lane (S ≤ θνz + C·y²) foi refutada em 12/10 (M-Core fix/ns-scaling-false, ns_19_false)
- Dependências: B3, L1; parâmetros: ∀ ν : ℝ, 0 < ν → ∀ u₀ : SchwartzMap ATK.LigacaoNS.E3 ATK.LigacaoNS.E3, (∀ x, ATK.LigacaoNS.div u₀ x = 0) → ∃ U P, ATK.LigacaoNS.SolucaoGlobal ν u₀ U P, EnstrophyAPrioriBound modeloNS, EnstrofiaGlobal, ATK.Conditional.NavierStokes.ClayStatementA ATK.LigacaoNS.modeloNS, ATK.FC.NS.ExistenceAndSmoothnessR3
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.NavierStokes.EnstrophyAPrioriBound` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-04 (NS-O3, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-04-P01: `OPEN_CORE` — `Uniform a priori enstrophy bound on each finite admissible time interval in modeloNS; historical B3 is a blowup criterion, not this estimate.`; fonte [M-Core@b669daf786:atk-kernel/ATK/Termos.lean:140](https://github.com/ShantiDraconis/M-Core/blob/b669daf786a696bdc017c74639a42494a2fdc765/atk-kernel/ATK/Termos.lean#L140)
- **Termo no kernel**: nenhum (resíduo)

### 5. `pnp` — `PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT`

- Registro `O4` (OPEN_MATH): SAT ∉ P (equivalente a P ≠ NP dada B4) — no lane: G2.1 = UniversalFailure(SATBits), aberta
- Dependências: B4, L2; parâmetros: SATLowerBoundCertificate, UniversalSATFailure, ATK.LigacaoPNP.PneNP, ATK.Conditional.PvsNP.SATNotInP ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT, ATK.Conditional.PvsNP.PneNP ATK.ModeloPNP.modeloPNP
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.PvsNP.SATNotInP` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-05 (P vs NP, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-05-P01: `OPEN_CORE` — `Prove SAT outside P in fixed faithful Turing model; arbitrary encoding countermodel cannot be reused.`; fonte [M-Core@b669daf786:atk-kernel/ATK/Termos.lean:193](https://github.com/ShantiDraconis/M-Core/blob/b669daf786a696bdc017c74639a42494a2fdc765/atk-kernel/ATK/Termos.lean#L193)
- **Termo no kernel**: nenhum (resíduo)

### 6. `modularidade` — `ATK.LigacaoBSD.Modularidade`

- Registro `sem_registro` (—): —
- OBL-06 (BSD-Modularidade, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-06-P01: `OPEN_CORE` — `Entire continuation and required finite analytic order for every genuine elliptic curve; conditional derivation via refined O7 remains available.`; fonte [M-Core@b669daf786:atk-kernel/ATK/LigacaoBSD.lean:85](https://github.com/ShantiDraconis/M-Core/blob/b669daf786a696bdc017c74639a42494a2fdc765/atk-kernel/ATK/LigacaoBSD.lean#L85)
- **Termo no kernel**: nenhum (resíduo)

### 7. `mordellWeil` — `ATK.LigacaoBSD.MordellWeil`

- Registro `sem_registro` (—): —
- OBL-07 (BSD-Mordell-Weil, `HISTORICAL_CERTIFICATE_RECOVERED`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-07-P01: `HISTORICAL_TYPE_AND_AXIOM_AUDIT_PASS`; fonte [M-Core@353b3fe2b5:docs/FINAL_ROOT_CERTIFICATES_BRIDGES_020.json](https://github.com/ShantiDraconis/M-Core/blob/353b3fe2b5fad2ad9bfe1c58b48991d3099b2d43/docs/FINAL_ROOT_CERTIFICATES_BRIDGES_020.json)
- Premissa OBL-07-P02: `CURRENT_DEPENDENCY_REUSE_PENDING`; fonte [M-Core@353b3fe2b5:docs/FINAL_ROOT_CERTIFICATES_BRIDGES_020.json](https://github.com/ShantiDraconis/M-Core/blob/353b3fe2b5fad2ad9bfe1c58b48991d3099b2d43/docs/FINAL_ROOT_CERTIFICATES_BRIDGES_020.json)
- Cadeia certificada (histórica): `ATK.MordellWeilGeral.mordellWeil` em [atk-kernel/ATK/MordellWeilGeral.lean:277@976198e0b4](https://github.com/ShantiDraconis/M-Core/blob/976198e0b42d1e9ec7c6fb1fb364dc777adfdc53/atk-kernel/ATK/MordellWeilGeral.lean#L277); axiomas propext, Classical.choice, Quot.sound; `CERTIFIED_AT_HISTORICAL_PIN_CURRENT_REUSE_PENDING`
- **Termo no kernel**: `ATK.MordellWeilGeral.mordellWeil` ([atk-kernel/ATK/MordellWeilGeral.lean:277](../ATK/MordellWeilGeral.lean#L277)) → `FINAL_ROOT.campo_mordellWeil`

### 8. `bsdB6` — `BSD.ponteB6 ATK.BSDRefinada.modeloCompleto`

- Registro `B6` (PROOF_REQUIRED): Gross–Zagier 1986; Kolyvagin 1988–89; Breuil–Conrad–Diamond–Taylor 2001
- Dependências: O6, O7, L4, Mod, MW; parâmetros: ATK.LigacaoBSD.Modularidade, ATK.Conditional.BSD.BSDFull modeloCompleto, ClayBSDCompleto, Weak ℚ, HasseWeilQ
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.BSD.GrossZagierKolyvagin` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-08 (BSD-B6, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-08-P01: `OPEN_CORE` — `Transport Gross–Zagier and Kolyvagin to the same genuine curve model for analytic rank ≤1; identify both ranks.`; fonte [M-Core@b669daf786:atk-kernel/ATK/Termos.lean:316](https://github.com/ShantiDraconis/M-Core/blob/b669daf786a696bdc017c74639a42494a2fdc765/atk-kernel/ATK/Termos.lean#L316)
- **Termo no kernel**: nenhum (resíduo)

### 9. `bsdO6` — `BSD.produtorO6 ATK.BSDRefinada.modeloCompleto`

- Registro `O6` (OPEN_MATH): posto analítico ≥ 2
- Dependências: B6, O7, L4, Mod, MW; parâmetros: ATK.LigacaoBSD.Modularidade, ATK.Conditional.BSD.BSDFull modeloCompleto, ClayBSDCompleto, Weak ℚ, HasseWeilQ
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.BSD.RankOpen` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-09 (BSD-O6, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-09-P01: `OPEN_CORE` — `Prove rank equality for every genuine curve with analytic rank ≥2; rank decomposition alone does not discharge either direction.`; fonte [M-Core@b669daf786:atk-kernel/ATK/Termos.lean:319](https://github.com/ShantiDraconis/M-Core/blob/b669daf786a696bdc017c74639a42494a2fdc765/atk-kernel/ATK/Termos.lean#L319)
- **Termo no kernel**: nenhum (resíduo)

### 10. `bsdO7` — `BSD.produtorO7 ATK.BSDRefinada.modeloCompleto`

- Registro `O7` (OPEN_MATH): Ш finito + fórmula do termo líder
- Dependências: B6, O6, L4, Mod, MW; parâmetros: ATK.LigacaoBSD.Modularidade, ATK.Conditional.BSD.BSDFull modeloCompleto, ClayBSDCompleto, Weak ℚ, HasseWeilQ
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.BSD.RefinedOpen` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-10 (BSD-O7, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-10-P01: `OPEN_CORE` — `Universal finiteness of Sha and exact leading coefficient identity`
- Premissa OBL-10-P02: `PARTIAL_LOCAL_TO_GLOBAL_TRANSPORT`
- **Termo no kernel**: nenhum (resíduo)

### 11. `hodgeB5` — `Hodge.ponteB5 H`

- Registro `B5` (PROOF_REQUIRED): Lefschetz (1,1) 1924; Lefschetz difícil
- Dependências: O5, L3; parâmetros: —
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.Hodge.KnownCases` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-11 (Hodge-B5, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-11-P01: `OPEN_CORE` — `Construct faithful Hodge model and cycle-class map; transport classical cases including Lefschetz (1,1) and high codimension.`; fonte [M-Core@b669daf786:atk-kernel/ATK/Termos.lean:265](https://github.com/ShantiDraconis/M-Core/blob/b669daf786a696bdc017c74639a42494a2fdc765/atk-kernel/ATK/Termos.lean#L265)
- **Termo no kernel**: nenhum (resíduo)

### 12. `hodgeO5` — `Hodge.produtorO5 H`

- Registro `O5` (OPEN_MATH): 2 ≤ p ≤ dim X − 2
- Dependências: B5, L3; parâmetros: —
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.Hodge.MiddleCodimension` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-12 (Hodge-O5, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-12-P01: `OPEN_CORE` — `Construct faithful Hodge model and prove rational Hodge classes algebraic in intermediate codimension; affine localization is auxiliary.`; fonte [M-Core@b669daf786:atk-kernel/ATK/Termos.lean:268](https://github.com/ShantiDraconis/M-Core/blob/b669daf786a696bdc017c74639a42494a2fdc765/atk-kernel/ATK/Termos.lean#L268)
- **Termo no kernel**: nenhum (resíduo)

### 13. `ymB7` — `YM.ponteB7 Y`

- Registro `B7` (PROOF_REQUIRED): Osterwalder–Schrader 1973/75
- Dependências: O8, L5; parâmetros: ATK.YMOficial.YMNucleo
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.YangMills.OSReconstruction` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-13 (Yang-Mills-B7, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-13-P01: `OPEN_CORE` — `Construct faithful L5 and relativistic OS reconstruction for actual quantum Yang–Mills; exclude vacuous model.`; fonte [M-Core@b669daf786:atk-kernel/ATK/Termos.lean:364](https://github.com/ShantiDraconis/M-Core/blob/b669daf786a696bdc017c74639a42494a2fdc765/atk-kernel/ATK/Termos.lean#L364)
- **Termo no kernel**: nenhum (resíduo)

### 14. `ymO8` — `YM.produtorO8 Y`

- Registro `O8` (OPEN_MATH): construção 4D com axiomas OS e clustering exponencial
- Dependências: B7, L5; parâmetros: ATK.YMOficial.YMNucleo
- Certificado exigido: teorema sem hipóteses `ATK.Conditional.YangMills.ConstructiveYM4D` sobre o modelo genuíno, compilado pelo kernel (Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, julgado por atk-kernel/scripts/universal_green.py
- OBL-14 (Yang-Mills-O8, `Aberta`): fonte original [docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json@c29e19de5f](https://github.com/ShantiDraconis/M-Core/blob/c29e19de5fed393d198c08771378de040d9bd86b/docs/FINAL_ROOT_EXACT_FIELD_LEDGER_001.json)
- Premissa OBL-14-P01: `OPEN_CORE` — `Construct genuine continuum 4D Yang–Mills and prove positive mass gap in same sector for each compact simple group.`; fonte [M-Core@b669daf786:atk-kernel/ATK/Termos.lean:368](https://github.com/ShantiDraconis/M-Core/blob/b669daf786a696bdc017c74639a42494a2fdc765/atk-kernel/ATK/Termos.lean#L368)
- **Termo no kernel**: nenhum (resíduo)

## Rotas condicionais históricas

| id | teorema | conclusão | campo | fonte | premissas |
|---|---|---|---|---|---|
| COND-TERM-01 | `RH.NB.NBHilbertData.finiteSpanApproximatesChi_of_DNToZero` | `D.FiniteSpanApproximatesChi rho` | rh | [m-core-riemann@f6d2ff21fc:lean/MCore/RH/NB/ZeroLimitFrontier.lean:86](https://github.com/ShantiDraconis/m-core-riemann/blob/f6d2ff21fc48a968c741a6de26de2ad6c1080c20/lean/MCore/RH/NB/ZeroLimitFrontier.lean#L86) | 2 |
| COND-TERM-02 | `rh_endpoint_of_adapter` | `RiemannHypothesis` | rh | [m-core-riemann@f6d2ff21fc:lean/MCore/K8.lean:17](https://github.com/ShantiDraconis/m-core-riemann/blob/f6d2ff21fc48a968c741a6de26de2ad6c1080c20/lean/MCore/K8.lean#L17) | 1 |
| COND-TERM-03 | `Real.CanonicalFinalProof.separation_certificate_closes` | `PneqNP` | pnp | [m-core-p-vs-np@9baa089b55:lean/MCore/Real/CanonicalFinalProof.lean:154](https://github.com/ShantiDraconis/m-core-p-vs-np/blob/9baa089b551d724d10874de66fcc3770067f208a/lean/MCore/Real/CanonicalFinalProof.lean#L154) | 1 |
| COND-TERM-04 | `Real.CanonicalFinalProof.target_failure_implies_p_ne_np` | `PneqNP` | pnp | [m-core-p-vs-np@9baa089b55:lean/MCore/Real/CanonicalFinalProof.lean:137](https://github.com/ShantiDraconis/m-core-p-vs-np/blob/9baa089b551d724d10874de66fcc3770067f208a/lean/MCore/Real/CanonicalFinalProof.lean#L137) | 2 |
| COND-TERM-05 | `Real.CanonicalSATBoundary.sat_internal_closure_implies_p_ne_np` | `PneqNP` | pnp | [m-core-p-vs-np@9baa089b55:lean/MCore/Real/CanonicalSATBoundary.lean:58](https://github.com/ShantiDraconis/m-core-p-vs-np/blob/9baa089b551d724d10874de66fcc3770067f208a/lean/MCore/Real/CanonicalSATBoundary.lean#L58) | 1 |
| COND-TERM-06 | `Real.FailProofAllGaps.failure_generator_implies_universal_failure` | `UniversalFailure language` | pnp | [m-core-p-vs-np@9baa089b55:lean/MCore/Real/FailProofAllGaps.lean:17](https://github.com/ShantiDraconis/m-core-p-vs-np/blob/9baa089b551d724d10874de66fcc3770067f208a/lean/MCore/Real/FailProofAllGaps.lean#L17) | 1 |
| COND-TERM-07 | `minimalSeparationInhabitant_closes` | `PneqNP` | pnp | [m-core-p-vs-np@9baa089b55:lean/MCore/MinimalInhabitant.lean:19](https://github.com/ShantiDraconis/m-core-p-vs-np/blob/9baa089b551d724d10874de66fcc3770067f208a/lean/MCore/MinimalInhabitant.lean#L19) | 1 |
| COND-TERM-08 | `BackwardAudit.all_exact_three_residues_yield_concrete_payload` | `ConcreteAlgebraicityPayload M` | hodgeO5 | [m-core-hodge@dcf769ab73:lean/MCore/BackwardAudit/ThreeResidueFailProofExact.lean:59](https://github.com/ShantiDraconis/m-core-hodge/blob/dcf769ab738a60121fa39b02f7297887f4561ffa/lean/MCore/BackwardAudit/ThreeResidueFailProofExact.lean#L59) | 1 |
| COND-TERM-09 | `BackwardAudit.all_three_residues_yield_concrete_payload` | `ConcreteAlgebraicityPayload M` | hodgeO5 | [m-core-hodge@dcf769ab73:lean/MCore/BackwardAudit/ThreeResidueFailProof.lean:61](https://github.com/ShantiDraconis/m-core-hodge/blob/dcf769ab738a60121fa39b02f7297887f4561ffa/lean/MCore/BackwardAudit/ThreeResidueFailProof.lean#L61) | 1 |
| COND-TERM-10 | `fa_hodge_to_algebraicity` | `GradedRationalHodgeConjecture G → ConcreteAlgebraicityPayload M` | hodgeO5 | [m-core-hodge@dcf769ab73:lean/MCore/FinalAttack.lean:35](https://github.com/ShantiDraconis/m-core-hodge/blob/dcf769ab738a60121fa39b02f7297887f4561ffa/lean/MCore/FinalAttack.lean#L35) | 1 |
| COND-TERM-11 | `hodge_implies_payload_at_boundary` | `ConcreteAlgebraicityPayload M` | hodgeO5 | [m-core-hodge@dcf769ab73:lean/MCore/K20.lean:23](https://github.com/ShantiDraconis/m-core-hodge/blob/dcf769ab738a60121fa39b02f7297887f4561ffa/lean/MCore/K20.lean#L23) | 2 |
| COND-TERM-12 | `k22_hodge_recovers_payload` | `ConcreteAlgebraicityPayload M` | hodgeO5 | [m-core-hodge@dcf769ab73:lean/MCore/K22.lean:42](https://github.com/ShantiDraconis/m-core-hodge/blob/dcf769ab738a60121fa39b02f7297887f4561ffa/lean/MCore/K22.lean#L42) | 3 |
| COND-TERM-13 | `BackwardAudit.witness_contract_closes_beal` | `BealConjecture` | beal | [m-core-beal@1094a79b89:lean/MCore/BackwardAudit/WithoutOracle.lean:8](https://github.com/ShantiDraconis/m-core-beal/blob/1094a79b89001da204ee323f37725fb84e37349d/lean/MCore/BackwardAudit/WithoutOracle.lean#L8) | 1 |
| COND-TERM-14 | `T1_v0_to_beal` | `BealConjecture` | beal | [m-core-beal@1094a79b89:lean/MCore/V012.lean:19](https://github.com/ShantiDraconis/m-core-beal/blob/1094a79b89001da204ee323f37725fb84e37349d/lean/MCore/V012.lean#L19) | 1 |
| COND-TERM-15 | `T26_missing_bridge_to_beal` | `BealConjecture` | beal | [m-core-beal@1094a79b89:lean/MCore/T26.lean:72](https://github.com/ShantiDraconis/m-core-beal/blob/1094a79b89001da204ee323f37725fb84e37349d/lean/MCore/T26.lean#L72) | 1 |
| COND-TERM-16 | `T35_all_gaps_to_beal` | `BealConjecture` | beal | [m-core-beal@1094a79b89:lean/MCore/T35.lean:96](https://github.com/ShantiDraconis/m-core-beal/blob/1094a79b89001da204ee323f37725fb84e37349d/lean/MCore/T35.lean#L96) | 1 |
| COND-TERM-17 | `T3_closes_beal` | `BealConjecture` | beal | [m-core-beal@1094a79b89:lean/MCore/V012.lean:183](https://github.com/ShantiDraconis/m-core-beal/blob/1094a79b89001da204ee323f37725fb84e37349d/lean/MCore/V012.lean#L183) | 1 |
| COND-TERM-18 | `T42_final_bundle_exports_beal` | `BealConjecture` | beal | [m-core-beal@1094a79b89:lean/MCore/T42.lean:45](https://github.com/ShantiDraconis/m-core-beal/blob/1094a79b89001da204ee323f37725fb84e37349d/lean/MCore/T42.lean#L45) | 1 |
| COND-TERM-19 | `closeBeal_from_commonPrime_witnesses` | `BealConjecture` | beal | [m-core-beal@1094a79b89:lean/MCore/K8.lean:27](https://github.com/ShantiDraconis/m-core-beal/blob/1094a79b89001da204ee323f37725fb84e37349d/lean/MCore/K8.lean#L27) | 1 |

## Prova e refutação no esqueleto proposicional

[`FINAL_ROOT.smt2`](FINAL_ROOT.smt2): 18 átomos livres, 61408 modelos da base.

| consulta | esperado | obtido |
|---|---|---|
| `nao_derivavel` | sat | sat |
| `consistente` | sat | sat |
| `residuo_suficiente` | unsat | unsat |
| `refutacao_esvazia` | unsat | unsat |
| `rh_necessario` | unsat | unsat |
| `necessario_rh` | unsat | unsat |
| `necessario_beal` | unsat | unsat |
| `necessario_nsO3` | unsat | unsat |
| `necessario_pnp` | unsat | unsat |
| `necessario_modularidade` | unsat | unsat |
| `necessario_bsdB6` | unsat | unsat |
| `necessario_bsdO6` | unsat | unsat |
| `necessario_bsdO7` | unsat | unsat |
| `necessario_hodgeB5` | unsat | unsat |
| `necessario_hodgeO5` | unsat | unsat |
| `necessario_ymB7` | unsat | unsat |
| `necessario_ymO8` | unsat | unsat |

## Emaranhamento universal

- **Fundamentos universais (leis, subleis, axiomas, classes numéricas)**: FINAL_ROOT/LAW-*.json (101 registros, 18 famílias; estado CONCEPTUAL_NOT_KERNEL_VERIFIED); axiomas Lean permitidos: propext, Classical.choice, Quot.sound; ℕ ℤ ℚ ℝ ℂ da Mathlib (lake-manifest.json)
- **Núcleo semântico**: ATK.ClosedMathReal.EnunciadosReais; ATK.ClosedMathReal.ClosedMathRealAlvo; ATK.ClosedMathReal.tres_lacunas_iff (RH, Beal, P vs NP: campo ⟺ enunciado real)
- **Núcleo rígido**: ATK.ConsolidatedProof.rigidCore; ATK.ConcreteProofGraph.not_empty_at_initial; resíduo atual: 12 campos
- **Operadores e vetores**: vetores V/F/C/N do registro (registro/GLOBAL_STATE.json); atk-kernel/mcnf/convergencia.py; FINAL_ROOT.py (operadores de geração, verificação e enumeração)
- **Parâmetros e invariantes**: FINAL_ROOT.toml; modelos H (Hodge) e Y (Yang–Mills); metadados c f pr e
- **Prova e refutação**: FINAL_ROOT.nonempty_iff_campos; FINAL_ROOT.nonempty_iff_residuo; FINAL_ROOT.alvo_de_residuo; FINAL_ROOT.vazio_se_refutado; ATK.FinalRoot.ns_depende_do_modelo; ATK.FinalRoot.pnp_depende_do_modelo; ATK.FinalRoot.rota_contracao_morta; FINAL_ROOT.smt2
- **Habitantes terminais**: campos com termo: nsB3, mordellWeil; FINAL_ROOT.FinalRootReal: nenhum habitante
- **FINAL_ROOT.lean**: atk-kernel/FINAL_ROOT/FINAL_ROOT.lean
- **Lake build + kernel Lean**: lake build FINAL_ROOT; FINAL_ROOT.olean / .ilean / .build.log (após build)
- **Certificação e auditoria transitiva**: FINAL_ROOT.axioms.json; FINAL_ROOT.certificate.json; FINAL_ROOT.sha256; FINAL_ROOT.provenance.json
- **JSON · LaTeX · PDF**: FINAL_ROOT.json; FINAL_ROOT.tex; FINAL_ROOT.pdf; FINAL_ROOT.md; FINAL_ROOT.dot

## Leis registradas

| registro | enunciado (atlas) | campo | escopo | fonte |
|---|---|---|---|---|
| LAW-LC-01 | inf DN=0 | rh | `CLOSURE_TARGET_OR_CRITERION` | [UNIVERSAL_LAW_ATLAS.json:932](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L932) |
| LAW-LC-02 | DN→0 | rh | `CLOSURE_TARGET_OR_CRITERION` | [UNIVERSAL_LAW_ATLAS.json:940](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L940) |
| LAW-LC-03 | DN_k→0 along unbounded indices | rh | `CLOSURE_TARGET_OR_CRITERION` | [UNIVERSAL_LAW_ATLAS.json:948](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L948) |
| LAW-LC-04 | sum(DN-DN+1)=D0 | rh | `CLOSURE_TARGET_OR_CRITERION` | [UNIVERSAL_LAW_ATLAS.json:956](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L956) |
| LAW-LC-05 | b^T G^+ b→1 | rh | `CLOSURE_TARGET_OR_CRITERION` | [UNIVERSAL_LAW_ATLAS.json:964](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L964) |
| LAW-LC-06 | chi in closed span | rh | `CLOSURE_TARGET_OR_CRITERION` | [UNIVERSAL_LAW_ATLAS.json:972](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L972) |
| LAW-LC-07 | all annihilators of generators annihilate chi | rh | `CLOSURE_TARGET_OR_CRITERION` | [UNIVERSAL_LAW_ATLAS.json:980](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L980) |
| LAW-LC-08 | DN_k+1 ≤ q DN_k with q<1 | rh | `CLOSURE_TARGET_OR_CRITERION` | [UNIVERSAL_LAW_ATLAS.json:988](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L988) |
| LAW-LC-09 | DN_k+1 ≤ (1-a_k) DN_k, sum a_k diverges | rh | `CLOSURE_TARGET_OR_CRITERION` | [UNIVERSAL_LAW_ATLAS.json:996](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L996) |
| LAW-LC-10 | forall eps>0 exists N,c residualSq N c<eps | rh | `CLOSURE_TARGET_OR_CRITERION` | [UNIVERSAL_LAW_ATLAS.json:1004](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1004) |
| LAW-LCA | — | modularidade | `PROPOSITION_ALIAS` | [LCA.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LCA.lean#L7) |
| LAW-LCDU | — | nsO3 | `PROPOSITION_ALIAS` | [LCDU.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LCDU.lean#L7) |
| LAW-LCPB | — | bsdB6 | `PROPOSITION_ALIAS` | [LCPB.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LCPB.lean#L7) |
| LAW-LCPS | — | bsdO6 | `PROPOSITION_ALIAS` | [LCPS.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LCPS.lean#L7) |
| LAW-LD-01 | C/log N | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:676](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L676) |
| LAW-LD-02 | C/(log N)^alpha | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:684](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L684) |
| LAW-LD-03 | C/loglog N | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:692](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L692) |
| LAW-LD-04 | C/log_iterated N | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:700](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L700) |
| LAW-LD-05 | C/sqrt N | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:708](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L708) |
| LAW-LD-06 | C/N | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:716](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L716) |
| LAW-LD-07 | C/N^alpha | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:724](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L724) |
| LAW-LD-08 | C*(log N)^beta/N^alpha | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:732](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L732) |
| LAW-LD-09 | C*exp(-alpha*N) | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:740](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L740) |
| LAW-LD-10 | C*exp(-N^alpha) | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:748](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L748) |
| LAW-LD-11 | C*exp(-(log N)^alpha) | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:756](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L756) |
| LAW-LD-12 | f(N)→0 | rh | `SUFFICIENT_RATE_TARGET` | [UNIVERSAL_LAW_ATLAS.json:764](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L764) |
| LAW-LDAR | — | hodgeO5 | `PROPOSITION_ALIAS` | [LDAR.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LDAR.lean#L7) |
| LAW-LELE | — | ymO8 | `PROPOSITION_ALIAS` | [LELE.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LELE.lean#L7) |
| LAW-LEP | — | beal | `PROPOSITION_ALIAS` | [LEP.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LEP.lean#L7) |
| LAW-LEXP | — | pnp | `PROPOSITION_ALIAS` | [LEXP.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LEXP.lean#L7) |
| LAW-LG-01 | Orthogonal projection | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:772](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L772) |
| LAW-LG-02 | Gram inverse | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:780](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L780) |
| LAW-LG-03 | Pseudoinverse | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:788](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L788) |
| LAW-LG-04 | Gram-Schmidt | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:796](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L796) |
| LAW-LG-05 | QR | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:804](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L804) |
| LAW-LG-06 | Spectral decomposition | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:812](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L812) |
| LAW-LG-07 | Mobius mollification | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:820](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L820) |
| LAW-LG-08 | Partial summation | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:828](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L828) |
| LAW-LG-09 | Regularization | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:836](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L836) |
| LAW-LG-10 | Diagonal approximation | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:844](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L844) |
| LAW-LG-11 | Nested subspaces | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:852](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L852) |
| LAW-LG-12 | Mellin transport | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:860](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L860) |
| LAW-LG-13 | Plancherel | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:868](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L868) |
| LAW-LG-14 | Spectral truncation | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:876](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L876) |
| LAW-LG-15 | Uniform integrability | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:884](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L884) |
| LAW-LG-16 | Dominated convergence | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:892](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L892) |
| LAW-LG-17 | Schur complement | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:900](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L900) |
| LAW-LG-18 | Residual correction | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:908](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L908) |
| LAW-LG-19 | Rational perturbation | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:916](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L916) |
| LAW-LG-20 | Adaptive approximation | rh | `AUXILIARY_MECHANISM` | [UNIVERSAL_LAW_ATLAS.json:924](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L924) |
| LAW-LIAA | — | bsdO7 | `PROPOSITION_ALIAS` | [LIAA.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LIAA.lean#L7) |
| LAW-LP-01 | Burnol lower bound | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1084](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1084) |
| LAW-LP-02 | Divergence of absolute majorant | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1092](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1092) |
| LAW-LP-03 | Restricted coefficient family floor | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1100](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1100) |
| LAW-LP-04 | Integrability failure | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1108](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1108) |
| LAW-LP-05 | Sequence convergence failure | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1116](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1116) |
| LAW-LP-06 | Type incompatibility | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1124](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1124) |
| LAW-LP-07 | Gram singularity | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1132](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1132) |
| LAW-LP-08 | Numerical instability | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1140](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1140) |
| LAW-LP-09 | Circularity | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1148](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1148) |
| LAW-LP-10 | Local counterexample | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1156](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1156) |
| LAW-LP-11 | Unauthorized axiom | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1164](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1164) |
| LAW-LP-12 | Semantic fidelity failure | rh | `PARTIAL_OBSTRUCTION` | [UNIVERSAL_LAW_ATLAS.json:1172](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1172) |
| LAW-LR-01 | exists delta>0 forall N DN≥delta | rh | `TERMINAL_REFUTATION_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1012](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1012) |
| LAW-LR-02 | inf DN>0 | rh | `TERMINAL_REFUTATION_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1020](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1020) |
| LAW-LR-03 | exists g orthogonal to all generators but not chi | rh | `TERMINAL_REFUTATION_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1028](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1028) |
| LAW-LR-04 | continuous linear functional separates chi from closed span | rh | `TERMINAL_REFUTATION_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1036](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1036) |
| LAW-LR-05 | exists delta>0 forall N b^T G^+ b≤1-delta | rh | `TERMINAL_REFUTATION_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1044](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1044) |
| LAW-LR-06 | dist(chi,closed span)>0 | rh | `TERMINAL_REFUTATION_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1052](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1052) |
| LAW-LR-07 | exists zeta zero with 1/2<Re(z)<1 | rh | `TERMINAL_REFUTATION_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1060](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1060) |
| LAW-LR-08 | sum(DN-DN+1)<D0 | rh | `TERMINAL_REFUTATION_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1068](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1068) |
| LAW-LR-09 | exists eps>0 forall N,c residualSq N c≥eps | rh | `TERMINAL_REFUTATION_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1076](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1076) |
| LAW-LRAC | — | hodgeB5 | `PROPOSITION_ALIAS` | [LRAC.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LRAC.lean#L7) |
| LAW-LRQ | — | ymB7 | `PROPOSITION_ALIAS` | [LRQ.lean:7](https://github.com/ShantiDraconis/M-Core/blob/2137cf4a9ce1fec92d81c49fd018e29a13afc0b8/atk-kernel/ATK/GeneratingLaws/LRQ.lean#L7) |
| LAW-LS-01 | Delta_N≥0 | rh | `CONDITIONAL_INCREMENTAL_IDENTITY_OR_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1180](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1180) |
| LAW-LS-02 | DN+1+Delta_N=DN | rh | `CONDITIONAL_INCREMENTAL_IDENTITY_OR_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1188](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1188) |
| LAW-LS-03 | DN=D0-sum_{k<N}Delta_k | rh | `CONDITIONAL_INCREMENTAL_IDENTITY_OR_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1196](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1196) |
| LAW-LS-04 | sum Delta_k=D0 | rh | `CONDITIONAL_INCREMENTAL_IDENTITY_OR_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1204](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1204) |
| LAW-LS-05 | sum Delta_k<D0 | rh | `CONDITIONAL_INCREMENTAL_IDENTITY_OR_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1212](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1212) |
| LAW-LS-06 | DN+1=(1-r_N)DN | rh | `CONDITIONAL_INCREMENTAL_IDENTITY_OR_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1220](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1220) |
| LAW-LS-07 | r_N=Delta_N/DN when DN>0 | rh | `CONDITIONAL_INCREMENTAL_IDENTITY_OR_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1228](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1228) |
| LAW-LS-08 | DN=D0 product_{k<N}(1-r_k) | rh | `CONDITIONAL_INCREMENTAL_IDENTITY_OR_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1236](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1236) |
| LAW-LS-09 | sum r_k diverges implies DN→0 | rh | `CONDITIONAL_INCREMENTAL_IDENTITY_OR_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1244](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1244) |
| LAW-LS-10 | sum r_k finite and all r_k<1 implies positive limit | rh | `CONDITIONAL_INCREMENTAL_IDENTITY_OR_TARGET` | [UNIVERSAL_LAW_ATLAS.json:1252](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L1252) |
| LAW-TR-LAW-1 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:191](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L191) |
| LAW-TR-LAW-10 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:355](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L355) |
| LAW-TR-LAW-11 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:376](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L376) |
| LAW-TR-LAW-12 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:397](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L397) |
| LAW-TR-LAW-13 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:414](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L414) |
| LAW-TR-LAW-14 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:431](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L431) |
| LAW-TR-LAW-15 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:450](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L450) |
| LAW-TR-LAW-16 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:468](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L468) |
| LAW-TR-LAW-17 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:486](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L486) |
| LAW-TR-LAW-2 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:209](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L209) |
| LAW-TR-LAW-3 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:226](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L226) |
| LAW-TR-LAW-4 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:245](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L245) |
| LAW-TR-LAW-5 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:263](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L263) |
| LAW-TR-LAW-6 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:281](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L281) |
| LAW-TR-LAW-7 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:300](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L300) |
| LAW-TR-LAW-8 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:317](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L317) |
| LAW-TR-LAW-9 | — | — | `TRANSPORT_SOURCE_RECORD` | [UNIVERSAL_LAW_ATLAS.json:335](https://github.com/ShantiDraconis/M-Core/blob/8e17541fb6e09c639217c1dad005daa0c977be15/Audit/UNIVERSAL_LAW_ATLAS.json#L335) |

## Leis por família

| família | registros | campos ligados |
|---|---|---|
| `LAW-LC` | 10 | rh |
| `LAW-LCA` | 1 | modularidade |
| `LAW-LCDU` | 1 | nsO3 |
| `LAW-LCPB` | 1 | bsdB6 |
| `LAW-LCPS` | 1 | bsdO6 |
| `LAW-LD` | 12 | rh |
| `LAW-LDAR` | 1 | hodgeO5 |
| `LAW-LELE` | 1 | ymO8 |
| `LAW-LEP` | 1 | beal |
| `LAW-LEXP` | 1 | pnp |
| `LAW-LG` | 20 | rh |
| `LAW-LIAA` | 1 | bsdO7 |
| `LAW-LP` | 12 | rh |
| `LAW-LR` | 9 | rh |
| `LAW-LRAC` | 1 | hodgeB5 |
| `LAW-LRQ` | 1 | ymB7 |
| `LAW-LS` | 10 | rh |
| `LAW-TR-LAW` | 17 | — |

## Formatos

| arquivo | finalidade | papel | existia no main |
|---|---|---|---|
| `FINAL_ROOT.lean` | Definição terminal, habitantes de campo, cadeia e auditoria de axiomas | FONTE_CANONICA | não |
| `FINAL_ROOT.json` | Índice universal bidirecional | ADENDO_GERADO | sim |
| `FINAL_ROOT.tex` | Texto científico da cadeia demonstrativa | GERADO | não |
| `FINAL_ROOT.pdf` | Publicação (compilada do .tex) | COMPILADO_DO_TEX | não |
| `FINAL_ROOT.py` | Gerador, verificador e operadores de investigação | FONTE_FERRAMENTA | não |
| `FINAL_ROOT.smt2` | Esqueleto proposicional: satisfatibilidade e refutação | GERADO | não |
| `FINAL_ROOT.toml` | Parâmetros e configuração de execução | GERADO | não |
| `FINAL_ROOT.yaml` | Orquestração dos processos | GERADO | não |
| `FINAL_ROOT.dot` | Grafo de dependências demonstrativas | GERADO | não |
| `FINAL_ROOT.md` | Documentação matemática e operacional | GERADO | não |
| `FINAL_ROOT.olean` | Artefato compilado pelo Lean | REQUER_LAKE_BUILD | não |
| `FINAL_ROOT.ilean` | Informações de elaboração | REQUER_LAKE_BUILD | não |
| `FINAL_ROOT.build.log` | Evidências de compilação | REQUER_LAKE_BUILD | não |
| `FINAL_ROOT.axioms.json` | Auditoria transitiva de axiomas | ADENDO_GERADO | sim |
| `FINAL_ROOT.certificate.json` | Certificação fundamentada em evidências | ADENDO_GERADO | sim |
| `FINAL_ROOT.dependencies.json` | Dependências diretas e transitivas | ADENDO_GERADO | sim |
| `FINAL_ROOT.witnesses.json` | Registro dos habitantes | ADENDO_GERADO | sim |
| `FINAL_ROOT.sha256` | Integridade criptográfica | GERADO | não |
| `FINAL_ROOT.provenance.json` | Origem, autoria, commits e datas | ADENDO_GERADO | sim |
| `lakefile.toml` | Alvo de compilação (lean_lib FINAL_ROOT) | ADENDO_MANUAL | sim |
| `lake-manifest.json` | Dependências fixadas | INALTERADO | sim |
| `lean-toolchain` | Versão exata do Lean | INALTERADO | sim |
| `FronteiraDN.lean` | Fronteira de D_N (campo rh): provas incondicionais e reciprocidade | FONTE_CANONICA | não |

## Reprodução

```bash
cd atk-kernel && lake exe cache get && lake build FINAL_ROOT
lake env lean FINAL_ROOT/FINAL_ROOT.lean > FINAL_ROOT/FINAL_ROOT.build.log
python3 FINAL_ROOT/FINAL_ROOT.py observe FINAL_ROOT/FINAL_ROOT.build.log
python3 FINAL_ROOT/FINAL_ROOT.py all && python3 FINAL_ROOT/FINAL_ROOT.py check
```
