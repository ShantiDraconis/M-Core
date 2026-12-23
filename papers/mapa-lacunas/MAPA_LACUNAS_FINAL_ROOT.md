# Mapa de lacunas do FINAL_ROOT — M-Core main

main 2e074ea · 2026-12-22 · cópia do Claude Doc correspondente; o Lean do mapa está em atk-kernel/ATK/MapaLacunas.lean (CLOSED_MATH, importado por ATKExtra).

## Resumo

No main 2e074ea (merge do #277), FINAL\_ROOT\_CLASSICAL está em 0/7 e nenhuma das sete obrigações tem um elo faltante estritamente mais fraco que o próprio problema. Isso não é falta de busca: é um lema lógico (seção Notas transversais). Com o certificado C provado, C ∧ G → Pᵢ dá G → Pᵢ; se G também é consequência de Pᵢ, então G ↔ Pᵢ.

O melhor elo possível é um resíduo equivalente ao problema, mas de domínio menor (menos expoentes, só posto analítico ≥ 2, só codimensões do meio). Os elos com domínio menor só existem para Beal internamente; para BSD, Hodge e NS eles dependem de pontes publicadas que não estão no kernel. As rotas quantitativas da RH (W\_N, Λ\_N, resíduo suavizado) são condições suficientes mais fortes que RH, não mais fracas.

- **Fechamento clássico:** `MCore.Terminal.FINAL_ROOT_CLASSICAL` (atk-kernel/ATK/TerminalObligationAudit.lean), alvo `FINAL_ROOT_SETE_OS C` com os sete enunciados de `ATK.EnunciadosOficiais` e YM na forma `ATK.YMOS.YM_OS`. Registro `obrigacoes`: seis PROOF\_REQUIRED (RH, PNP, NS, YM, BSD, Beal) e Hodge WITNESS\_REQUIRED. `nenhuma_fechada` e `seis_fieis` são teoremas. `final_root_sete_classico` mostra que o tipo é habitado classicamente por `if h : P then inl else inr`, logo o tipo sozinho não certifica nada: o que conta é um `w_i` construtivo explícito.
- **Fechamento FDE:** `ATK.FDEClosure.CLOSED_FDE` sobre `ATK.Coexistence.FINAL_ROOT_MATH`. `closedFDE_RH_Beal : CLOSED_FDE specSeteParcial 2` existe (RH e Beal, valor (1,1) com não trivialidade da teoria terminal). `closed_fde_nao_decide` prova que CLOSED\_FDE vale para `False` e para `True`, logo não é CLOSED\_MATH e não move o clássico.
- **Achado RH.2:** `ATK.ObligationChains.RH_Edrei` é exatamente o tipo de `ATK.XiCresc.tn_de_rh` (atk-kernel/ATK/XiCrescimento.lean:333, no build `ATK`). O registro foi corrigido no mesmo PR: `elosAbertos` (CLOSED_MATH), `registro/CHAIN_GRAPH.json`, `registro/HIPOTESES_VARREDURA_20261222.json` (classe a) e o texto de `w_RH` em `obrigacoes`.
- **Kernel neste mapa:** a descarga de RH.2 e o lema de não enfraquecimento estão em atk-kernel/ATK/MapaLacunas.lean, importado por `ATKExtra.lean` e compilado em 22/12 (Lean 4.35.0): CLOSED_MATH, 3 axiomas padrão (os dois lemas lógicos sem axioma). Nada foi rodado no Railway.

Estados usados: os do registro (`ATK.ConvergenceLedger.ObState`). PR #276 (auditoria de axiomas de 13 módulos, 204 teoremas) está aberto, não mesclado, e os 13 módulos dele são outros (BealCrossSieve, ConvergenceLedger, UnifiedObligations e afins), não os módulos de rota citados abaixo.

## RH

O elo de RH é equivalente a RH em todas as formas certificadas; as rotas quantitativas são suficientes e mais fortes. Estado: `w_RH` PROOF\_REQUIRED, enunciado fiel.

**Enunciado.** `ATK.EnunciadosOficiais.RH := RiemannHypothesis` (zeta da Mathlib), em atk-kernel/ATK/EnunciadosOficiais.lean. Refutação: `rh_refutacao` (um zero não trivial fora da reta).

**Elo faltante** (texto, não está no repo):

```lean
theorem w_RH_elo : IsEmpty ATK.ForaDaLinha.ZeroFora := sorry
-- equivalentes no kernel: ATK.ObligationChains.RH_TN, ATK.ObligationChains.RH_DInf,
-- Tendsto ATK.Conditional.Riemann.DN atTop (𝓝 0)
```

**Equivalente ou mais fraco:** equivalente. `ATK.ForaDaLinha.riemann_iff_vazio`, `ATK.NecessidadeRH.rh_iff_DN`, `ATK.UnifiedObligations.rh_unificada` e `ATK.XiCresc.rh_iff_tn` são teoremas incondicionais.

**Módulos do kernel que servem a esse elo** (conferidos no código; todos em `ATK` ou `ATKExtra` salvo indicação):

- `ATK.ResiduoPontual` (#277): `residualSq_serie`, `DN_le_serie` (D\_N ≤ W\_N), `B_cota`. Só falta a mesma redução para o resíduo suavizado.
- `ATK.RotaNaoSuavizada`: `B_bloco`, `bloco_cota` (Σ\_{N≤m<2N} B\_N(m)² ≤ 4N²·W\_N), `mertens_bloco`.
- `ATK.ResiduoMoebius`: `B_eq_soma_alta`, `B_nulo_abaixo`, `B_frac`, `B_periodico_mmc`, `media_periodica`, `abel_cota`, `cauda_abel`, `peso_bloco`.
- `ATK.SetaDN`: `rh_iff_energia_o`, `tendsto_zero_iff_soma_log`, `potencia_implica_rh`, `potencia_refutada_de_piso` (condicional a `ATK.ContracaoDN.PisoLog`, Burnol, não formalizado), `potencia_refutada_fora`, `uniforme_refutada`, `moebius_floor`.
- `ATK.ZeroInfinito`: `residuo_log_deriv`, `ordem_pos_de_zero`, `ordem_zeta_finita`, `germe_zeta_um`, `lhopital_ordem`.
- `ATK.VarreduraHipoteses` (#270): `BaezDuarteCriterion` provada, `LogDerivPositivity` refutada.
- `ATK.ElosFortalecidos`: `rh2_sem_genero_refutado`, `rh4_finito_refutado`; `ATK.RHCD3Insuficiente.cd3_nao_suficiente`; `ATK.JanelasOrdemK`.
- `ATK.TruncamentoCauda.cauda_decide`: camada lógica geral, não toca ζ.
- `ATK.LogarithmicLoss` (`lower`, `upper`, `telescoping`): o fonte existe, mas o módulo não está em `ATK.lean` nem em `ATKExtra.lean` e atk-kernel/logarithmic-loss-evidence.json diz SOURCE\_PUBLISHED\_KERNEL\_PENDING. Serve à forma produto de `SetaDN.tendsto_zero_iff_soma_log`. O mesmo vale para `ATK.ArithmeticClosure` (`scale_comp`, `residue_period`, `tail_uniqueness`, `finite_weight`), kernel PENDING.

**Coordenadas candidatas e testes**

| Coordenada G | Relação com RH | Estado |
| --- | --- | --- |
| `IsEmpty ZeroFora`, `RH_TN`, `RH_DInf`, D\_N → 0 | equivalentes (teoremas) | PROOF\_REQUIRED |
| W\_N → 0 com μ truncado corrigido | suficiente via `DN_le_serie`; mais forte | REFUTED analítico (ROTA\_NAO\_SUAVIZADA.md); no kernel só o passo `bloco_cota` |
| Λ\_N = ln N·W\_N limitado | implica W\_N → 0, logo ainda mais forte | falso para o μ não suavizado (consequência da linha acima) |
| W^s\_N → 0 com μ(k)(1 − ln k/ln N) | suficiente após a redução integral → série suavizada; mais forte (inferido: não conheço teorema que a derive só de RH) | CONVERGING até N = 10⁴, não fecha |
| D\_N ≤ C·N^(−δ) | suficiente, mais forte | REFUTED sob PisoLog e sob ¬RH (`SetaDN`) |
| `RH_CD3`, `RH_CDk k` | necessárias, não suficientes | RH ⇒ RH\_CDk agora sem hipótese (`MapaLacunas.rh_cdk_de_rh`); suficiência refutada para sequências gerais (`cd3_nao_suficiente`) |
| `LogDerivPositivity` | suficiente | REFUTED (`nao_logDerivPositivity`) |

Com RH.2 descarregado, o lado da refutação ganhou forma incondicional: uma janela de Toeplitz negativa dos aₙ de Ξ, de qualquer ordem, refuta RH (`MapaLacunas.nao_rh_de_janela`, `nao_rh_de_janelaK`, `nao_rh_de_menor`). As janelas de ordem 3 a 6 em n = 0…40 observadas até hoje são positivas, o que não decide nada.

**Conclusão:** a única coordenada honesta que fecha w\_RH é equivalente a RH. A rota suavizada do O1–O8 é a candidata mais concreta, mas é condição suficiente mais forte.

## P vs NP

O elo de P vs NP é SAT ∉ P sobre as máquinas da Mathlib, equivalente ao problema porque Cook–Levin já está no kernel. Estado: `w_PNP` PROOF\_REQUIRED, enunciado fiel.

**Enunciado.** `ATK.EnunciadosOficiais.PNP := ATK.LigacaoPNP.PneNP` (`classeP ≠ classeNP` sobre `Turing.FinTM2` em tempo polinomial), atk-kernel/ATK/LigacaoPNP.lean. Fidelidade: `ATK.EnunciadosOficiais.pnp_iff_modelo` (via `ATK.ModeloPNP.fiel`).

**Elo faltante:**

```lean
theorem w_PNP_elo :
    ATK.ModeloPNP.SAT ∉ ATK.ModeloPNP.modeloPNP.P := sorry
-- = ATK.Termos.PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
-- obstrução: ATK.CadeiaCompleta.ObstrucaoPNP (SAT ∈ P)
```

**Equivalente ou mais fraco:** equivalente. `ATK.ClosedMathReal.lacuna_pnp_iff : produtorO4 … ↔ PneNP`, usando `ATK.CookLevinNP.cookLevin` (no build `ATK`).

**Módulos que servem:** `ATK.CookLevinNP`, `ATK.ModeloPNP`, `ATK.LigacaoPNP`, `ATK.ClosedMathReal.lacuna_pnp_iff`. Nenhum dos módulos de rota citados no pedido (SetaDN, ResiduoMoebius e afins) toca P vs NP. `ATK.TruncamentoCauda.nat_sem_cauda` só registra que a camada de cauda não afeta contagens em ℕ.

**Coordenadas candidatas.** Nenhuma não equivalente. Cotas inferiores para modelos restritos (circuitos monótonos, profundidade constante) são estritamente mais fracas, mas não suficientes, e não há no kernel transferência delas para `FinTM2`. `ATK.FinalRoot.pnp_depende_do_modelo` mostra que o enunciado paramétrico antigo é verdadeiro num modelo e falso noutro, por isso o elo só faz sentido sobre `modeloPNP`.

**Conclusão:** a única coordenada honesta é equivalente ao problema.

## Navier–Stokes

O elo de NS é a cota a priori da enstrofia (O3) no modelo genuíno; com o critério de explosão B3, que já é teorema, O3 basta, e com a recíproca de Tao, ainda não formalizada, O3 é equivalente a NS. Estado: `w_NS` PROOF\_REQUIRED, enunciado fiel ao (A) do Clay.

**Enunciado.** `ATK.EnunciadosOficiais.NS := ATK.ClosedMathReal.NSReal`: para ν > 0 e u₀ de Schwartz com divergência nula, existe solução global (`ATK.LigacaoNS.SolucaoGlobal`). `ns_iff_clay` liga ao modelo `ATK.LigacaoNS.modeloNS`.

**Elo faltante:**

```lean
theorem w_NS_elo :
    ATK.Conditional.NavierStokes.EnstrophyAPrioriBound ATK.LigacaoNS.modeloNS := sorry
-- = ATK.Termos.NS.produtorO3 ATK.LigacaoNS.modeloNS
```

**Equivalente ou mais fraco:** equivalente módulo um teorema publicado. B3 é `ATK.NSCriterio.criterio` (build `ATK`), então B3 ∧ O3 → NS já é teorema (`ns_conditional`). A volta NS → O3 está em `ATK.PonteNS.produtorO3_iff` e `cota_de_clayA`, que recebem `ATK.PonteNS.EnstrofiaGlobal` (Tao, arXiv:1108.1165, Cor. 11.1) como hipótese. Só com o kernel, O3 é uma condição suficiente que pode ser mais forte; com a recíproca de Tao, é equivalente.

**Módulos que servem:** `ATK.NSCriterio.criterio`, `ATK.PonteNS` (`limitada_de_global`, `cota_de_clayA`, `produtorO3_iff`, `CertificadoExplosao`, `refuta`, `certificado_nega_O3`), `ATK.ObligationChains.ns_dado_pequeno`, `ATK.NSExplosao.explosao_comparacao`, `ATK.CadeiaCompleta.ObstrucaoNS` e `explosao_de_obstrucao` (fora do build, ver Notas).

**Coordenadas candidatas e testes**

| Coordenada G | Relação com NS | Estado |
| --- | --- | --- |
| O3 (cota de enstrofia em \[0, T)) | suficiente com B3; equivalente com Tao | PROOF\_REQUIRED |
| NS.1 `NS_Desigualdade` (y’ ≤ −a·y + b·y³) | não suficiente: só dá dado pequeno (`ns_dado_pequeno`) | PROOF\_REQUIRED; a variante NS.1 ⇒ dados grandes está REFUTED (`explosao_comparacao`) |
| Regime de dado pequeno | estritamente mais fraca e não suficiente | teorema condicional a NS.1 |
| Certificado de explosão (`PonteNS.CertificadoExplosao`) | lado ¬NS, com Tao | WITNESS\_REQUIRED |

**Conclusão:** a única coordenada que fecha é O3, equivalente a NS módulo a recíproca de Tao. O pedido cita um “bloco NS recusado”; não encontrei esse bloco por esse nome no repo nem no registro (o único recusado do `KERNEL_DELTA.json` é `ATK.PiDigest.UniversalRuptureTensor`), então não o classifico aqui.

## Yang–Mills

O elo de YM é a própria construção: um limite contínuo de Wilson com OS0–OS3, não gaussiano e com lacuna, para cada grupo compacto simples. É equivalente a `YM_OS` por definição. Estado: `w_YM` PROOF\_REQUIRED, enunciado fiel por decisão do titular (22/12).

**Enunciado.** `ATK.YMOS.YM_OS` em atk-kernel/ATK/YMOsterwalderSchrader.lean (hash congelado em `registro/ENUNCIADOS_CONGELADOS.json`). O alvo clássico com YM nessa forma é `MCore.Terminal.FINAL_ROOT_SETE_OS`. A forma Wightman `ATK.YMOficial.YMNucleo` depende da ponte OS → Wightman, também PROOF\_REQUIRED.

**Elo faltante:**

```lean
theorem w_YM_elo : ATK.YMOS.YM_OS := sorry
-- por grupo: ∀ N (G : Subgroup (UN N)), CompactoSimples G → ∀ μ (Haar de probabilidade),
--   ∃ W, LimiteContinuo μ W ∧ OS1 W ∧ OS2 W ∧ OS3 W ∧ NaoGaussiana W ∧ ∃ Δ > 0, GapEuclidiano W Δ
```

**Equivalente ou mais fraco:** equivalente (é o enunciado). Não há certificado parcial no kernel que reduza o domínio, por exemplo a SU(2).

**Módulos que servem:** `ATK.YMOS` (`densidade_um`, `nula_OS1`, `nula_OS2`, `nula_OS3`, `nula_gap`, `cumulante_zero`, `nula_gaussiana`), `ATK.YMOficial.YMNucleo`, `ATK.EnunciadosOficiais.ym_nucleo`. `ATK.ResiduoYM` (`OSConverse`, `O8_de_clay`) existe, mas só entra no grafo por `ATK.CadeiaCompleta`, que não está no build.

**Coordenadas candidatas e testes**

| Coordenada G | Relação com YM\_OS | Estado |
| --- | --- | --- |
| OS1 ∧ OS2 ∧ OS3 ∧ lacuna, sem `NaoGaussiana` | mais fraca, mas vazia: a família nula satisfaz | REFUTED como alvo fiel (`nula_OS1`–`nula_OS3`, `nula_gap`, `nula_gaussiana`) |
| YM\_OS restrito a um grupo, por exemplo SU(2) | estritamente mais fraca, não suficiente | sem módulo; seria certificado parcial, não fecha w\_YM |
| Rede finita com acoplamento forte (lacuna na rede) | estritamente mais fraca; falta o limite contínuo | sem módulo no main |

**Conclusão:** a única coordenada que fecha é equivalente ao problema. O teste de kernel já feito mostra que tirar a não gaussianidade torna o alvo trivial, então esse conjunto não pode ser enfraquecido.

## BSD

O elo de BSD tem duas partes, O6 (posto analítico ≥ 2) e O7 (fórmula refinada); O6 tem domínio menor que o problema, mas só depois de usar modularidade e Gross–Zagier–Kolyvagin, que ainda são hipóteses. Estado: `w_BSD` PROOF\_REQUIRED, enunciado fiel.

**Enunciado.** `ATK.EnunciadosOficiais.BSD := ATK.BSDRefinada.ClayBSDCompleto`, isto é `ATK.LigacaoBSD.ClayBSD` (para toda curva elíptica sobre ℚ existe continuação F com `analyticOrderAt F 1 = postoMW E`) e `FormulaRefinada E` para toda curva. Arquivos atk-kernel/ATK/BSDRefinada.lean e LigacaoBSD.lean.

**Elo faltante:**

```lean
theorem w_BSD_elo :
    ATK.Termos.BSD.produtorO6 ATK.BSDRefinada.modeloCompleto ∧
    ATK.Termos.BSD.produtorO7 ATK.BSDRefinada.modeloCompleto := sorry
-- O6: ∀ E, 2 ≤ analyticRank E → rank E = analyticRank E
-- O7: ∀ E, RefinedFormula E
-- e ainda as pontes: ATK.LigacaoBSD.Modularidade, ATK.Termos.BSD.ponteB6 (GZK)
```

**Equivalente ou mais fraco:** com modularidade e GZK como teoremas, O6 ∧ O7 é equivalente a BSD (`ATK.Termos.BSD.decomposicao`, `ATK.BSDRefinada.bsdFull_iff`). O6 cobre só posto analítico ≥ 2, então tem domínio menor, mas não é mais fraco módulo os teoremas publicados. Só com o kernel, sem modularidade e GZK, O6 ∧ O7 não fecha BSD.

**Módulos que servem:** `ATK.MordellWeilGeral.mordellWeil` (teorema no build `ATK`, saiu das pontes), `ATK.LigacaoBSD.continuacao_unica`, `ATK.LigacaoBSD.posto_iff`, `ATK.BSDRefinada.bsdFull_iff`, `ATK.Conditional.BSD.bsd_rank_conditional`.

**Coordenadas candidatas e testes**

| Coordenada G | Relação com BSD | Estado |
| --- | --- | --- |
| O6 ∧ O7, com modularidade e GZK | equivalente módulo teoremas publicados; O6 com domínio menor | PROOF\_REQUIRED; modularidade e GZK não formalizados |
| Posto ≤ 1 (GZK) | estritamente mais fraca, não suficiente | teorema publicado, fora do kernel |
| Paridade do posto | necessária, não suficiente | sem módulo |

**Conclusão:** nenhuma coordenada mais fraca. O melhor resultado é transformar modularidade e GZK em teoremas do kernel, o que é formalização de matemática publicada, não matemática aberta, e reduziria o elo aberto a O6 ∧ O7.

## Hodge

Hodge está um passo antes das outras: falta construir as três construções genuínas (analitificação, decomposição de Hodge, classe de ciclo) para o enunciado ser fiel. Só depois disso há um elo matemático, as codimensões do meio. Estado: `w_Hodge` WITNESS\_REQUIRED, enunciado não fiel sem dados externos.

**Enunciado.** `ATK.EnunciadosOficiais.Hodge C := ATK.HodgeOficial.HodgeOficial C`, relativo a `C : ATK.HodgeOficial.ConstrucoesHodge` (campos `an`, `hodge`, `cl`), em atk-kernel/ATK/HodgeOficial.lean. `ATK.HodgeOficial.hodge_cl_zero_iff` mostra que, com `cl` nula, o enunciado vira “toda classe de Hodge é zero”: com construções degeneradas o enunciado muda.

**Elo faltante** (duas camadas):

```lean
-- camada 0 (WITNESS_REQUIRED): construir C genuíno
def C_genuino : ATK.HodgeOficial.ConstrucoesHodge := sorry
theorem C_genuino_fiel : <an V ≅ X(ℂ) clássico ∧ hodge = decomposição de Hodge ∧ cl = classe de ciclo> := sorry
-- camada 1 (PROOF_REQUIRED): codimensões do meio
theorem w_Hodge_elo :
    ATK.Termos.Hodge.produtorO5 (ATK.HodgeOficial.modelo C_genuino) := sorry
-- e a ponte B5: ATK.Termos.Hodge.ponteB5 (casos conhecidos, Lefschetz (1,1))
```

**Equivalente ou mais fraco:** com B5 como teorema, O5 (2 ≤ p ≤ dim X − 2) é equivalente a Hodge (`ATK.Termos.Hodge.decomposicao`, `ATK.Conditional.Hodge.hodge_conditional`). O5 tem domínio menor, mas não é mais fraco módulo Lefschetz (1,1). A camada 0 não é matemática aberta: é formalização ausente da Mathlib.

**Módulos que servem:** `ATK.HodgeAnalitico` (`isClosed_zeros`, `compactSpace_PN`, `t2Space_PN`, `compactSpace_XC`: X(ℂ) a partir do ideal, compacto e Hausdorff), `ATK.HodgeCartas` (cartas afins de ℙᴺ(ℂ): `isOpen_Uaf`, `coord_secao`, `secao_coord`, `continuous_levanta`, e a estrutura de variedade complexa do #256), `ATK.HodgeOficial.modelo`, `hodgeOficial_iff_modelo`.

**Coordenadas candidatas e testes**

| Coordenada G | Relação com Hodge | Estado |
| --- | --- | --- |
| O5 com C genuíno e B5 | equivalente módulo Lefschetz (1,1); domínio menor | bloqueada pela camada 0 |
| C com `cl` nula | muda o enunciado | REFUTED como enunciado fiel (`hodge_cl_zero_iff`) |
| Casos conhecidos (p ≤ 1 ou p ≥ dim X − 1) | estritamente mais fraca, não suficiente | teorema publicado (B5), fora do kernel |

**Próximos passos de construção** (do registro): ponte esquema ↔ ideal, X(ℂ) como subvariedade complexa, de Rham (ausente da Mathlib), decomposição de Hodge, classe de ciclo.

**Conclusão:** não há coordenada mais fraca; antes de qualquer elo matemático vem a camada 0.

## Beal

Beal é a única linha em que o kernel já reduziu o domínio do elo só com provas internas: sobram os ternos de expoentes cujo mdc não é múltiplo de 3 nem de 4 (fora três padrões 4-4-2). O resíduo continua equivalente a Beal. Estado: `w_Beal` PROOF\_REQUIRED, enunciado fiel.

**Enunciado.** `ATK.EnunciadosOficiais.Beal := ATK.Conditional.Beal.BealConjecture` (a, b, c > 0, x, y, z > 2, aˣ + bʸ = cᶻ ⇒ primo comum), atk-kernel/ATK/Conditional/Beal.lean.

**Elo faltante:**

```lean
theorem w_Beal_elo : ATK.BealFermatDescent.ExclusaoResidualDescida := sorry
-- ∀ a b c x y z, 0 < a, b, c → 2 < x, y, z → ¬ 3 ∣ mdc(x,y,z) → ¬ 4 ∣ mdc(x,y,z) →
--   ¬(4∣x ∧ 4∣y ∧ 2∣z) → ¬(4∣x ∧ 2∣y ∧ 4∣z) → ¬(2∣x ∧ 4∣y ∧ 4∣z) →
--   Nat.Coprime a b → a^x + b^y ≠ c^z
```

**Equivalente ou mais fraco:** equivalente, sem hipótese: `ATK.BealCompleto.beal_incondicional : BealConjecture ↔ ExclusaoResidualDescida`. O domínio é menor (`ATK.BealUniforme.beal_mult3`, `beal_mult4`, `beal_familia` fecham 3 ∣ mdc e 4 ∣ mdc com FLT para 3 e 4 da Mathlib), mas a força é a mesma. Com FLT e Darmon–Merel (B2, B8, publicados, fora do kernel) o resíduo cai para `ExclusaoResidualFinal` (`ATK.FinalRoot.verde_fiel_iff_final`), ainda equivalente módulo esses teoremas.

**Módulos que servem:** `ATK.BealUniforme` (`sem_solucao_de_flt`, `beal_de_flt`, `beal_mult3`, `beal_mult4`, `beal_familia`), `ATK.BealFermatDescent` (`residual442_iff_descida`, `descida_iff_pairwise`), `ATK.BealCompleto` (`beal_incondicional`, `dm_iff_final`), `ATK.ObligationChains` (`Beal_Caixas`, `caixaDec`, `caixa_de_dec`, `caixa4`), `ATK.BealCaixasReflexao.caixa10` (por `decide +kernel`).

**Coordenadas candidatas e testes**

| Coordenada G | Relação com Beal | Estado |
| --- | --- | --- |
| `ExclusaoResidualDescida` | equivalente sem hipótese; domínio menor | PROOF\_REQUIRED |
| `ExclusaoResidualFinal` (mdc ≤ 2), com FLT e Darmon–Merel | equivalente módulo teoremas publicados | PROOF\_REQUIRED; B2 e B8 fora do kernel |
| `bealCaixa B` para B fixo | estritamente mais fraca, não suficiente | caixas 4 e 10 VERIFIED |
| `Beal_Caixas` (todas as caixas) | equivalente (`beal_iff_caixas`) | PROOF\_REQUIRED |
| Famílias com mdc múltiplo de um primo p ≥ 5 | estritamente mais fraca; precisaria de FLT para p | FLT geral não está na Mathlib |

**Conclusão:** o resíduo interno já é o menor domínio possível com o que está no kernel, e é equivalente a Beal. Não há coordenada mais fraca que feche.

## Notas transversais

### Por que não existe elo estritamente mais fraco

Se C já é teorema e C ∧ G → Pᵢ, então G → Pᵢ. Se G também é consequência de Pᵢ (um resíduo), então G ↔ Pᵢ. Logo um elo suficiente nunca é estritamente mais fraco que o problema: ou é equivalente (resíduo), ou é mais forte (condição suficiente que Pᵢ não implica). O que pode encolher é o domínio do elo (menos expoentes, menos postos, menos codimensões), não a sua força. Lean em atk-kernel/ATK/MapaLacunas.lean:

```lean
theorem sem_elo_estritamente_mais_fraco {C G P : Prop} (hC : C) (h : C ∧ G → P) :
    ¬ ((P → G) ∧ ¬ (G → P)) := fun hw => hw.2 (elo_implica hC h)
```

O único jeito honesto de um elo ficar mais fraco é C ainda não ser teorema: a lacuna passa para uma ponte publicada (FLT e Darmon–Merel para Beal, GZK e modularidade para BSD, Lefschetz (1,1) para Hodge, Tao para NS). Formalizar essas pontes é trabalho de formalização, não matemática aberta, e depois disso o elo volta a ser equivalente.

Condições estritamente mais fracas existem do lado da refutação: uma necessária N de Pᵢ refutada refuta Pᵢ. Exemplos no main: `RH_CDk k` (agora consequência de RH sem hipótese), `bealCaixa B`, o regime de dado pequeno de NS.

### RH.2 e o registro

`ATK.ObligationChains.RH_Edrei := RiemannHypothesis → RH_TN`, com `RH_TN := (toep ATK.XiTP.aXi).IsTotallyNonneg`. `ATK.XiCresc.tn_de_rh : RiemannHypothesis → (toep aXi).IsTotallyNonneg` (XiCrescimento.lean:333, build `ATK`) tem exatamente esse tipo. O registro tratava RH.2 como aberto em quatro lugares, corrigidos no mesmo PR:

- `ATK.ObligationChains.elosAbertos`: (“RH.2 RH\_Edrei”, “PROOF\_REQUIRED”).
- `registro/CHAIN_GRAPH.json`: `RH_Edrei` em `abertos` e como elo aberto de `rh_iff_tn`, `nao_rh_de_menor`, `nao_rh_de_janela`, `dinf_iff_tn`.
- `registro/HIPOTESES_VARREDURA_20261222.json`: `RH_Edrei` como hipótese aberta.
- `MCore.Terminal.obrigacoes`, texto de `w_RH`: “RH.2 precisa de gênero (sem gênero refutado)”. A variante sem gênero está de fato refutada (`rh2_sem_genero_refutado`), mas RH.2 com a estrutura de Ξ está provado.

Não mudei esses arquivos: `TerminalObligationAudit.lean` tem hash em `ENUNCIADOS_CONGELADOS.json` e o pedido era só leitura. A descarga está em `ATK.MapaLacunas.rh_edrei`, com `rh_iff_tn`, `nao_rh_de_menor`, `nao_rh_de_janela`, `nao_rh_de_janelaK`, `rh_cd3_de_rh`, `rh_cdk_de_rh` e `dinf_iff_tn` sem hipótese.

### As declarações \*\_esvazia

Em `ATK.CadeiaCompleta`, `zero_fora_esvazia`, `beal_esvazia`, `ns_esvazia`, `pnp_esvazia`, `bsd_esvazia`, `hodge_esvazia` e `ym_esvazia` recebem um habitante da obstrução como hipótese e concluem que o `FINAL_ROOT` real é vazio. São implicações; nenhuma obstrução está habitada. Além disso, `CadeiaCompleta` não está em `ATK.lean` nem em `ATKExtra.lean`.

### Material ainda não certificado

Pelo lema acima, nenhum módulo, certificado ou não, pode conter um elo suficiente estritamente mais fraco que Pᵢ. Conferi o que o pedido citou:

| Material | Estado real no main 2e074ea | O que contém |
| --- | --- | --- |
| `ATK.TerminalFoundation` | sem sorry, sem axiom; fora do build | lógica geral (`inhabitant_transfer`, `bilateral_exclusion`, `proposition_witness`) |
| `ATK.TerminalWitnesses` | sem sorry; fora do build; importa `CadeiaCompleta` | interface de montagem (`assemble`, `terminal`), sem testemunha |
| `ATK.ZeroInfinityDuality` | sem sorry; fora do build | `reciprocal_threshold`, `bilateral`, `coexistence` sobre reais |
| `ATK.CompressionFoundation` | sem sorry; fora do build | `contraction`, `obstruction`, `relative_step`: a forma de contração já refutada para D\_N sob PisoLog |
| `ATK.CadeiaCompleta` | sem sorry; fora do build | `lacunas_iff`, `final_root_iff_sem_obstrucoes`, \*\_esvazia: reformulações equivalentes |
| `ATK.SpectralBridge` | em `ATKExtra`, sem `sorry` no código (a palavra só aparece em comentários) | `no_finite_degree_bridge`, `no_polynomial_bridge`: refuta pontes de grau finito; as pontes Hurwitz, Selberg e Berry–Keating são só tipos |
| `ATK.LogarithmicLoss`, `ATK.ArithmeticClosure` | fora do build; evidência diz KERNEL\_PENDING | identidades auxiliares |
| Rotas do O1–O8 (Λ\_N limitado, resíduo suavizado, cotas de 22/12, PR #274 aberto) | numéricas e parcialmente no kernel | condições suficientes mais fortes que RH (seção RH) |

“Fora do build” quer dizer que o módulo não é importado, nem transitivamente, por `ATK.lean` ou `ATKExtra.lean`; a O1–O8 relatou que esses cinco compilam, mas isso não está no `KERNEL_DELTA.json`. Não achei no repo nem no registro uma lista de 177 módulos pendentes; os inventários que existem são `LEAN_FORA_DO_MAIN.json` (152 itens) e `KERNEL_DELTA.json` (117 módulos, 116 COMPILADO e 1 FALHOU). Pelo lema, a resposta não depende da lista: nenhum deles contém uma coordenada com elo estritamente mais fraco.

### Tentativas registradas como falhas ou vazias

- W\_N → 0 com μ truncado corrigido: REFUTED (analítico; kernel só o passo `bloco_cota`).
- D\_N ≤ C·N^(−δ): REFUTED sob PisoLog e sob ¬RH.
- `RH_CD3` suficiente: REFUTED para sequências gerais (`cd3_nao_suficiente`).
- RH.2 sem gênero, RH.4 finito, `LogDerivPositivity`: REFUTED.
- YM\_OS sem não gaussianidade: satisfeito pela família nula, logo vazio.
- Hodge com `cl` nula: muda o enunciado.
- NS.1 ⇒ dados grandes: REFUTED (`explosao_comparacao`).

### Estado de kernel deste mapa

atk-kernel/ATK/MapaLacunas.lean está num PR no M-Core e ainda não foi compilado: o ambiente desta tarefa não conseguiu baixar o toolchain Lean (o proxy recusou o download), e nada foi rodado no Railway. O arquivo não é importado por `ATK.lean` nem por `ATKExtra.lean`, então não afeta o build atual. Para verificar: `cd atk-kernel && lake env lean ATK/MapaLacunas.lean` sobre um build pronto.

## Subelos (22/12, noite): decomposição em partes estritamente mais fracas

Pelo lema `sem_elo_estritamente_mais_fraco`, nenhum elo único fica estritamente mais fraco que `Pᵢ`. O que dá para fazer é decompor `Pᵢ` numa família `(∀ j, Gⱼ) ↔ Pᵢ` em que cada `Gⱼ` é consequência de `Pᵢ` e alguns `Gⱼ` estão provados. Estados por subelo em `registro/SUBELOS_20261222.json`; teoremas em `atk-kernel/ATK/SubelosRH.lean`.

**RH** (todas as equivalências no kernel, 3 axiomas padrão):

| Família | Equivalência | Subelo provado | Fronteira |
|---|---|---|---|
| Semiplanos `Z σ₀` | `rh_iff_Z`: RH ↔ ∀ σ₀ > 1/2, Z σ₀ | `Z 1` | σ₀ < 1: OPEN_MATH |
| Larguras `Largura f` | `rh_iff_largura`: RH ↔ ∀ f < 1/2 | `f = 1/(256·(9+4\|t\|)⁴·(3+3\|t\|))` | `c/log\|t\|`: PROOF_REQUIRED (publicado) |
| Alturas `RHAte T` | `rh_iff_RHAte` | `T < √3/2` | `T < 14,13`: VERIFICATION_REQUIRED (Arb) |
| Limiares `E ε` | `rh_iff_E`: RH ↔ ∀ ε > 0, ∃ N, D_N < ε | `ε > 1` | `ε > 0,0471`: VERIFICATION_REQUIRED (Arb, N = 10⁴) |
| Rota suavizada `SuaveLog C` | suficiente: `rh_de_suaveLog` | — | CONVERGING (·ln N = 0,43 em N = 10⁴) |

**Beal** (`atk-kernel/ATK/SubelosBeal.lean`):

| Família | Equivalência | Subelo provado | Fronteira |
|---|---|---|---|
| Triplos `BealFor x y z` | `beal_iff_forall_bealFor` | `d ∣ mdc(x,y,z)`, `d ∈ {3,4,5,7,11,13,17,19}` (`bealFor_mdc`) | fator ≥ 23: PROOF_REQUIRED; `mdc ≤ 2`: OPEN_MATH |
| Caixas `bealCaixa B` | `beal_iff_caixas` | `B ≤ 10` (`caixa_ate_dez`) | `B` maior: VERIFICATION_REQUIRED (decidível) |

**NS, P vs NP, YM, BSD, Hodge** (`atk-kernel/ATK/SubelosOutros.lean`): a decomposição é pelo objeto quantificado.

| w_i | Equivalência | Subelo provado no kernel | Publicado (PROOF_REQUIRED) | Aberto |
|---|---|---|---|---|
| NS | `ns_iff`: ∀ ν, ∀ u₀, NSDado | `u₀ = 0` (`nsDado_zero`) | dado pequeno (Fujita–Kato), axissimétrico sem swirl | dado grande (O3) |
| P vs NP | `pne_np_iff`: ∃ L ∈ NP, L ∉ P | — | Cook–Levin (fixa L₀ = SAT) | SAT ∉ P |
| YM | `ym_iff`: ∀ N G, YMGrupo | — | — | todo grupo |
| BSD | `bsd_iff`: ∀ E, BSDCurva | — | posto analítico ≤ 1 (GZK) | posto ≥ 2 |
| Hodge | `hodge_iff`: ∀ V p, HodgeGrau | — | p = 1 (Lefschetz), p = dim − 1 | 2 ≤ p ≤ dim − 2 |

P vs NP é existencial: um único candidato `L₀ ∈ NP \ P` basta, e a família em ∀ (tempo `n^k`) só aparece depois de fixar `L₀` NP-completo.

## Inventário dos elos (23/12) e FLT p ≥ 23

`atk-kernel/scripts/ElosSweep.lean` percorre o ambiente compilado (`ATK` + `ATKExtra`) e classifica todo teorema cuja conclusão é `Pᵢ`, `¬Pᵢ` ou `G ↔ Pᵢ`, ou que tem `Pᵢ` como hipótese. Resultado em `registro/ELOS_INVENTARIO_20261223.json` (382 teoremas):

| w_i | Equivalências incondicionais | Equivalências condicionais | Consequências de Pᵢ | Suficientes |
|---|---|---|---|---|
| RH | 118 (+13 com ¬RH) | 19 | 150 | 0 |
| Beal | 23 (+1 com ¬Beal) | 6 | 5 | 0 |
| BSD | 10 | 11 | 4 | 2 (condicionais) |
| PNP | 5 | 2 | 0 | 0 |
| Hodge | 3 | 2 | 0 | 0 |
| NS | 2 | 0 | 0 | 0 |
| YM | 2 | 0 | 4 | 0 |

Nenhum teorema incondicional tem `Pᵢ` como conclusão, como esperado. As equivalências são as coordenadas candidatas; cada uma herda a dificuldade de `Pᵢ` (lema `sem_elo_estritamente_mais_fraco`).

**FLT p ≥ 23 em Beal.** `ATK.SubelosBeal.bealFor_mdc_regular`: todo primo ímpar regular `p ∣ mdc(x,y,z)` dá `BealFor x y z`. O elo exato para `p = 23, 29, 31` é `IsRegularPrime p` (números de classes 3, 8, 9). O método usado para 11–19 (anel de inteiros principal, cota de Minkowski) não se aplica, porque `𝓞(ℚ(ζ₂₃))` não é principal; falta o cálculo do grupo de classes no kernel ou o critério de Kummer por números de Bernoulli. Para os irregulares (37, 59, 67, …) o elo é FLT(p) (Wiles).

## De la Vallée Poussin: primeiro passo no kernel (23/12)

`atk-kernel/ATK/ZetaTruncada.lean` (3 axiomas padrão):

* `zeta_truncada`: para `Re s > 0`, `s ≠ 1`, `N ≥ 1`, `ζ(s) = Σ_{m≤N} m^{-s} + N^{1-s}/(s−1) − s∫_N^∞ {u} u^{-s-1} du` (somação de Abel bloco a bloco a partir de `ATK.ZetaStrip.H_eq_zeta`).
* `norm_zeta_log`: para `N ≥ 2`, `1 ≤ |t| ≤ N`, `max(1/2, 1 − 1/log N) ≤ σ ≤ 2`, `‖ζ(σ+it)‖ ≤ e·(6 + log N)`.

As cotas de `ATK.ZetaRegiao` eram lineares em `|t|`, e por isso a largura provada decai como `|t|⁻⁵`. Com a cota logarítmica, falta a cota de Lipschitz em `σ` (fator `log² N`, mesma forma truncada) para refazer o argumento 3–4–1 e obter largura `c/log⁹(|t|+2)`. A largura `c/log(|t|+2)` de de la Vallée Poussin pede ainda `Re(ζ'/ζ)` com Hadamard ou o lema de Landau, que não estão no kernel.

**Tentativa circular registrada (23/12).** L'Hôpital nas duas polaridades de `D·T = 1` (`D/(1/T)` e `T/(1/D)`, `T' = −D'T²`): como `1/T ≡ D`, a razão vale 1 em toda ordem e só devolve a identidade; o próprio texto pede uma segunda equação independente. O operador já está em `ATK.ZeroInfinito` (#268). A segunda equação independente disponível no kernel é a do lado de Báez-Duarte: `D_N = residualSq` mínimo (matriz de Gram), com `D_N ≤ W_N` (`ATK.ResiduoPontual`) e a rota suavizada `SuaveLog → RH` (`ATK.SubelosRH`).

## Gram/Schur de Báez-Duarte e perda relativa (23/12)

`atk-kernel/ATK/GramSchur.lean` (3 axiomas padrão; certificado em `registro/GRAM_SCHUR_20261223.json`, texto em `docs/convergencia-unificada/GRAM_SCHUR.tex`):

* `schur_quad`, `schur_pos`: identidade de Schur para `yᵀM⁻¹y` e `s > 0` (álgebra linear geral).
* `DN_succ`: `D_{N+1} = D_N − u_N²/s_N`, `s_N > 0`; `DN_telescopia`: `D_N = D_1 − Σ_{k<N} u_k²/s_k`.
* `rh_iff_soma_schur`: `RH ⟺ Σ_k u_k²/s_k → D_1`. É elo **equivalente**, não mais fraco.
* `perda_relativa`: `1 − D_{N+1}/D_N = u_N²/(s_N D_N)`; `rh_de_minorante_blocos`: minorante por blocos com soma divergente ⇒ RH (elo **suficiente**).

Arb (384 bits, Gram de Vasyunin conferida contra o kernel e contra quadratura): `D_64 = 0,0113760403`, `D_64·ln 65 = 0,0475`, perto de `2 + γ − log 4π ≈ 0,0462`. O minorante pontual `c/((n+2)ln(n+2))` falha em `n` isolados; as perdas por bloco diádico ficam acima de `ln 2/ln 2N` até `N = 32`, compatível com a forma por blocos, sem provar.

Convenção: no kernel `D_1 ≈ 0,858212` (`L²(0, ∞)`); `0,3142575` é a convenção `L²(0, 1)`.

**Commit externo 4294e45** (relative-loss-chain.json): fora do main (diverge 11/5); o JSON é cópia dos 12 fontes em a571cb0 e os 12 blobs conferem; os nomes citados existem (`ClosureCalculus` no pacote `lean/`, os outros no build do atk-kernel); o produtor segue OPEN_MATH, como o próprio JSON diz.

## Ordem logarítmica (23/12, auditoria do commit externo 8616aa6)

**Auditoria.** O commit `8616aa66de6394d3aa04ced066d43a06010ea61a` ("Formalize classical logarithmic order and iterated log criteria") não está no main (diverge 14 à frente, 7 atrás em 23/12 01:55). Contém um único arquivo, `atk-kernel/FINAL_ROOT/dependencies/classical-logarithmic-order.md` (1481 bytes, 7 linhas de texto), sem nenhum código Lean; o próprio arquivo diz "analytic proof, not kernel checked". O relatório colado descreve mais do que o arquivo contém: não há nele operador de extração de termo constante de polinômios de Laurent nem nomes de declarações a conferir.

**Conteúdo e o que já está no kernel.** O texto define `Λ = −x D'/D` e o análogo discreto `Λ_n = log(D_n/D_{n+1})/log((n+1)/n)`, com a telescopia `log(D_1/D_N) = Σ Λ_n log((n+1)/n)`. No kernel (`ATK.GramSchur`, 3 axiomas padrão):

* `log_telescopia`: `Σ_{n=1}^{N−1} log(D_n/D_{n+1}) = log(D_1/D_N)`;
* `rh_iff_log_diverge`: `RH ⟺ Σ_n log(D_n/D_{n+1}) → ∞` (elo **equivalente**).

O texto conclui que uma cota inferior positiva de `Λ_n` dá decaimento polinomial; esse ramo já está refutado no kernel sob o piso de Burnol (`ATK.SetaDN.potencia_refutada_de_piso`), e os D_N certificados (`registro/GRAM_SCHUR_20261223.json`) dão `Λ_n → 0` (ordem `1/log n`), o caso que o próprio texto chama de inconclusivo.

**Elo que falta.** A extração de parâmetros vale para modelos finitos (potências de `x` e de logaritmos iterados, ou Laurent finito). `D_N` não é um modelo finito desses, e o próprio texto diz que não há hierarquia logarítmica finita universal. O elo novo é a representação fiel de `D_N` por um modelo finito com controle explícito do erro de truncamento; estado OPEN_MATH.
