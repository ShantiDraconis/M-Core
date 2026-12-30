# Oráculo: árvore de goals do FINAL_ROOT real (29/12/2026)

> **Atualização 30/12:** a [reconciliação atual das 11 folhas](FOLHAS_RECONCILIADAS_20261230.md) substitui a descrição antiga dos tipos reduzidos; o mapa bruto abaixo permanece histórico. Nenhuma folha está incondicionalmente preenchida.

Gerado por `atk-kernel/mcnf/oraculo_arvore.py` a partir do ambiente compilado do kernel. Delta do registro: 0.

- Declarações do kernel até o FINAL_ROOT: 218 ({'inductive': 13, 'def': 152, 'ctor': 12, 'theorem': 40, 'rec': 1}); axiomas fora do padrão: nenhum.
- Raiz: `Nonempty (FINAL_ROOT (SReal H Y c f pr e))` ⟺ `c ∧ f ∧ pr ∧ e ∧ ATK.Oraculo.FolhasAbertas H Y (ATK.Oraculo.final_root_iff_folhas)`.
- Rodadas do laço: folha: nada, negação da folha: nada. duas rodadas sem resultado no kernel: parou.

## Os 14 campos de `Lacunas H Y`

| Campo | Goal | Estado | Fecho ou nota | Só a própria folha |
| --- | --- | --- | --- | --- |
| `rh` | `ATK.Termos.RH.produtor` | OPEN_MATH | equivalente ao enunciado do problema: ATK.Termos.RH.exato, ATK.ClosedMathReal.lacuna_rh_iff | sim |
| `beal` | `ATK.Termos.Beal.produtor` | OPEN_MATH | equivalente ao enunciado do problema: ATK.ClosedMathReal.lacuna_beal_iff, ATK.Termos.Beal.exato | sim |
| `nsB3` | `ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS` | CLOSED_MATH | `ATK.ObligationsClosed.B3` — fechado por termo do kernel | não |
| `nsO3` | `ATK.Termos.NS.produtorO3 ATK.LigacaoNS.modeloNS` | OPEN_MATH | nenhuma premissa no kernel além da própria folha | sim |
| `pnp` | `ATK.Termos.PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT` | OPEN_MATH | equivalente ao enunciado do problema: ATK.ClosedMathReal.lacuna_pnp_iff | sim |
| `modularidade` | `ATK.LigacaoBSD.Modularidade` | PROOF_REQUIRED | `ATK.BSDContinuationBound.modularidade_of_refined` — reduzido ao campo bsdO7 | não |
| `mordellWeil` | `ATK.LigacaoBSD.MordellWeil` | CLOSED_MATH | `ATK.MordellWeilGeral.mordellWeil` — fechado por termo do kernel | não |
| `bsdB6` | `ATK.Termos.BSD.ponteB6 ATK.BSDRefinada.modeloCompleto` | OPEN_MATH | nenhuma premissa no kernel além da própria folha | sim |
| `bsdO6` | `ATK.Termos.BSD.produtorO6 ATK.BSDRefinada.modeloCompleto` | OPEN_MATH | nenhuma premissa no kernel além da própria folha | sim |
| `bsdO7` | `ATK.Termos.BSD.produtorO7 ATK.BSDRefinada.modeloCompleto` | OPEN_MATH | nenhuma premissa no kernel além da própria folha | sim |
| `hodgeB5` | `ATK.Termos.Hodge.ponteB5 H` | OPEN_MATH | nenhuma premissa no kernel além da própria folha | sim |
| `hodgeO5` | `ATK.Termos.Hodge.produtorO5 H` | OPEN_MATH | nenhuma premissa no kernel além da própria folha | sim |
| `ymB7` | `ATK.Termos.YM.ponteB7 Y` | OPEN_MATH | nenhuma premissa no kernel além da própria folha | sim |
| `ymO8` | `ATK.Termos.YM.produtorO8 Y` | OPEN_MATH | nenhuma premissa no kernel além da própria folha | sim |

## Premissas candidatas que o kernel já liga a cada campo

- **rh**: `ATK.Termos.RH.exato` ⟺ `RiemannHypothesis` · `ATK.ClosedMathReal.lacuna_rh_iff` ⟺ `RiemannHypothesis`
- **beal**: `ATK.ClosedMathReal.lacuna_beal_iff` ⟺ `ATK.Conditional.Beal.BealConjecture` · `ATK.Termos.Beal.exato` ⟺ `ATK.Conditional.Beal.BealConjecture`
- **pnp**: `ATK.ClosedMathReal.lacuna_pnp_iff` ⟺ `ATK.LigacaoPNP.PneNP`
- **modularidade**: `ATK.BSDContinuationBound.modularidade_of_refined`: ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto (mais forte (premissa → folha)) · `ATK.LigacaoBSDTestes.modularidade_de_continuacao`: ∀ (W : WeierstrassCurve ℚ), W.IsElliptic → ∃ F, ATK.LigacaoBSD.Continuacao W F (mais forte (premissa → folha)); ∀ (W : WeierstrassCurve ℚ), W.IsElliptic → ∃ s₀, LSeriesSummable (ATK.LigacaoBSDTestes.coef W) s₀ (mais forte (premissa → folha)) · `ATK.BSDContinuationBound.modularidade_iff_continuation` ⟺ `∀ (E : WeierstrassCurve ℚ), E.IsElliptic → ∃ F, ATK.LigacaoBSD.Continuacao E F`
- **mordellWeil**: `ATK.MordellWeilGeral.mordellWeil`:  · `ATK.BSDInvariantes.mordellWeil_of_fraco`: ATK.BSDInvariantes.MordellWeilFraco (mais forte (premissa → folha))

## Testemunha final por componente

| Componente | Campos abertos |
| --- | --- |
| RH | `rh` |
| Beal | `beal` |
| NS | `nsO3` |
| PvsNP | `pnp` |
| BSD | `bsdB6`, `bsdO6`, `bsdO7` |
| Hodge | `hodgeB5`, `hodgeO5` |
| YM | `ymB7`, `ymO8` |

Termo verificado: nenhum dos 7 componentes; buracos nomeados = os 11 campos de FolhasAbertas. Metadados ainda abertos: complete, faithful, provenance, empiricalValidation.

## As 52 perguntas distintas do registro

| Linha | Hipótese | Lei | Estado | Classe |
| --- | --- | --- | --- | --- |
| 648 | `P02G21G22Attack.G21Pointwise` | nenhuma | OPEN_MATH | P vs NP: equivalente ao problema ou mais forte |
| 930 | `MCore.BealConjecture` | dual (par 740) | OPEN_MATH | Beal: equivalente ao problema ou familia aberta |
| 972 | `_root_.RiemannHypothesis` | dual (par 988) | OPEN_MATH | RH: equivalente ou mais forte que RH (ou refutacao de RH); regra 4: so tentativa |
| 755 | `P02SelfCodeExistence.SelfCodeExistence` | nenhuma | OPEN_MATH | P vs NP: equivalente ao problema ou mais forte |
| 2623 | `R2.OpenBridge` | nenhuma | OPEN_MATH | RH: equivalente ou mais forte que RH (ou refutacao de RH); regra 4: so tentativa |
| 608 | `P02SemanticSelfSubstitution.TotalClockSemanticCollision` | nenhuma | OPEN_MATH | P vs NP: equivalente ao problema ou mais forte |
| 1561 | `R0.ConcreteLogRate` | nenhuma | OPEN_MATH | RH: equivalente ou mais forte que RH (ou refutacao de RH); regra 4: so tentativa |
| 705 | `InP (SATBits circuitBitEncoding)` | nenhuma | OPEN_MATH | P vs NP: equivalente ao problema ou mais forte |
| 1695 | `MCore.T59FLTBeyondThree` | nenhuma | OPEN_MATH | FLT p>3: so VERIFIED_EXTERNAL, nao CLOSED_MATH |
| 1145 | `BSDBridge.AnalyticContinuation` | nenhuma | OPEN_MATH | BSD: continuacao analitica (Hasse-Weil via modularidade), publicado |
| 2085 | `EncodedFinalProof.EncodedUniversalSATFailure` | nenhuma | OPEN_MATH | P vs NP: equivalente ao problema ou mais forte |
| 1479 | `OpenMath.ATK_Q3_TwoFourPrime` | dual (par 1704) | OPEN_MATH | Beal Q3 (4,4,p): publicado so em parte (Bennett-Ellenberg-Ng); paridade ja certificada no #361 |
| 1148 | `MCore.BSDRankDefectVanishing` | nenhuma | OPEN_MATH | BSD: equivalente ao problema, fracao dele ou parametro generico de E |
| 1246 | `HodgeMaterialEndpointProbe.ProbeHodgeStatement G` | nenhuma | OPEN_MATH | Hodge: produtor concreto ausente |
| 1480 | `OpenMath.ATK_Q4_OneFourEqual` | dual (par 1706) | OPEN_MATH | Beal Q4 (4,p,p): reduz a (p,p,2), Darmon-Merel; nao formalizado |
| 1481 | `OpenMath.ATK_Q5_OneFourDistinct` | dual (par 1708) | OPEN_MATH | Beal Q5-Q7: familias abertas em geral |
| 1482 | `OpenMath.ATK_Q6_TwoEqualOdd` | dual (par 1710) | OPEN_MATH | Beal Q5-Q7: familias abertas em geral |
| 1483 | `OpenMath.ATK_Q7_ThreeDistinctOdd` | dual (par 1712) | OPEN_MATH | Beal Q5-Q7: familias abertas em geral |
| 2471 | `KleeneUniversalBridge` | nenhuma | OPEN_MATH | P vs NP: equivalente ao problema ou mais forte |
| 702 | `UniversalCookLevinMaterializer` | nenhuma | OPEN_MATH | P vs NP: equivalente ao problema ou mais forte |
| 714 | `A1.YM_B60_UNCONDITIONAL_TARGET` | nenhuma | OPEN_MATH | Yang-Mills: produtor concreto ausente |
| 724 | `Weak ℚ` | nenhuma | OPEN_MATH | BSD: equivalente ao problema, fracao dele ou parametro generico de E |
| 1443 | `Fronteira.RodgersTao` | nenhuma | OPEN_MATH | publicado (Rodgers-Tao 2018); falta formalizacao do tipo interno |
| 2575 | `SeparationCertificate` | nenhuma | OPEN_MATH | P vs NP: equivalente ao problema ou mais forte |
| 796 | `Start` | nenhuma | OPEN_MATH | FinalFail.Start: nao triado nesta rodada |
| 1061 | `NavierStokes.EnstrophyAPrioriBound modeloNS` | nenhuma | OPEN_MATH | Navier-Stokes: cota a priori global, aberta |
| 1134 | `MCore.BSDSameCarrierRankEqualityTarget` | nenhuma | OPEN_MATH | BSD: equivalente ao problema, fracao dele ou parametro generico de E |
| 619 | `UniformLogBound` | nenhuma | OPEN_MATH | RH: equivalente ou mais forte que RH (ou refutacao de RH); regra 4: so tentativa |
| 937 | `DarmonMerel` | nenhuma | OPEN_MATH | publicado (Darmon-Merel 1997); depende de modularidade |
| 961 | `BealCompleto.ExclusaoResidualFinal` | nenhuma | OPEN_MATH | Beal: equivalente ao problema ou familia aberta |
| 993 | `QuasiRiemann.FaixaLivre (1 / 2) (7 / 8)` | nenhuma | OPEN_MATH | RH: equivalente ou mais forte que RH (ou refutacao de RH); regra 4: so tentativa |
| 1006 | `NPnaoEmPpoly` | nenhuma | OPEN_MATH | P vs NP: equivalente ao problema ou mais forte |
| 1023 | `MCore.BSDRealizableLowRankExternalContract Realizable` | compressão (com 1136) | OPEN_MATH | BSD: equivalente ao problema, fracao dele ou parametro generico de E |
| 1032 | `Collatz.CollatzConjecture` | nenhuma | OPEN_MATH | Collatz: aberta |
| 1133 | `OpenMath.BSDP2ResidualOpenMath M S` | compressão (com 2053) | OPEN_MATH | BSD: equivalente ao problema, fracao dele ou parametro generico de E |
| 1135 | `BSDMaterialEndpointProbe.ProbeBSDStatement` | nenhuma | OPEN_MATH | BSD: equivalente ao problema, fracao dele ou parametro generico de E |
| 1136 | `MCore.BSDRealizableHighRankProducer Realizable` | compressão (com 1023) | OPEN_MATH | BSD: equivalente ao problema, fracao dele ou parametro generico de E |
| 1142 | `OpenMath.BSDP1ResidualOpenMath M S` | compressão (com 2057) | OPEN_MATH | BSD: equivalente ao problema, fracao dele ou parametro generico de E |
| 1277 | `PlattTrudgian2021` | compressão (com 1278) | VERIFICATION_REQUIRED (numérica externa) | certificado numerico externo (Platt-Trudgian / janela Arb) |
| 1278 | `JanelaArb2026` | compressão (com 1277) | VERIFICATION_REQUIRED (numérica externa) | certificado numerico externo (Platt-Trudgian / janela Arb) |
| 1382 | `A1.YANG_MILLS_HABITANT_OPEN_MATH` | nenhuma | OPEN_MATH | Yang-Mills: produtor concreto ausente |
| 1519 | `BohrLandau.CrescimentoN` | nenhuma | OPEN_MATH | publicado (Riemann-von Mangoldt, lado inferior); B10 |
| 1737 | `Identidades.VonKoch1901` | nenhuma | PROOF_REQUIRED (⟸ provado no PR #404; falta ⟹) | publicado (von Koch 1901); exige formula explicita |
| 1862 | `PontesRH.HilbertPolya` | nenhuma | OPEN_MATH | RH: equivalente ou mais forte que RH (ou refutacao de RH); regra 4: so tentativa |
| 1884 | `∀ p ∈ Finset.Icc 1 ⌊(M K)⌋₊, (hp : p.Prime) → p ≠ n → haveI : Fact (p.` | instância (n = 7, PR #396) | OPEN_MATH | parametro de lema de biblioteca (pid2/pid5); falso para n generico; fechado no unico uso concreto n=7 (termo novo) |
| 2028 | `(Set.range (MordellWeilCorpo.phi R)).Finite` | instância (PR #396) | OPEN_MATH | parametro de lema para corpo F qualquer; sobre corpo de numeros ja e MordellWeilNumero.finito_phi |
| 2053 | `Nonempty (RefinedOnSubdomain M S)` | compressão (com 1133) | OPEN_MATH | BSD: equivalente ao problema, fracao dele ou parametro generico de E |
| 2057 | `Nonempty (RankOnSubdomain M S)` | compressão (com 1142) | OPEN_MATH | BSD: equivalente ao problema, fracao dele ou parametro generico de E |
| 2137 | `∀ C : ℝ, ∃ x : ℝ, 2 ≤ x ∧ C * (Real.sqrt x * Real.log x ^ 2) < |Biblio` | nenhuma | OPEN_MATH | RH: equivalente ou mais forte que RH (ou refutacao de RH); regra 4: so tentativa |
| 2572 | `full.VanishingProducer` | nenhuma | OPEN_MATH | RH: equivalente ou mais forte que RH (ou refutacao de RH); regra 4: so tentativa |
| 2630 | `EndpointBridge P` | dominante (2274, 2300) | OPEN_MATH | RH: equivalente ou mais forte que RH (ou refutacao de RH); regra 4: so tentativa |
| 2666 | `B02DenseScientificInhabitant` | nenhuma | OPEN_MATH | Beal: equivalente ao problema ou familia aberta |

Regra de axioma: axioma novo fica em `atk-kernel/ATK/Axiomas/` e o nó fechado com ele vira CLOSED_AXIOM; axioma igual ou equivalente à obrigação é rejeitado. Nesta rodada o oráculo não criou nenhum axioma.
