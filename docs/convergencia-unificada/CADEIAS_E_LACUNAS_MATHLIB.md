# Cadeias de elos, testemunhas terminais e o que falta na Mathlib (21/12/2026)

Arquivo Lean: `atk-kernel/ATK/ObligationChains.lean`. Grafo gerado por
`atk-kernel/scripts/ChainGraph.lean` → `registro/CHAIN_GRAPH.json`.

## RH

| Elo | Enunciado | Estado |
| --- | --- | --- |
| `ATK.XiTP.rh_de_tn` | TN(aₙ de Ξ) ⇒ RH | aceito (já na main) |
| `rh_unificada` | RH ⟺ D_∞ = 0 | aceito (#246) |
| `tn_janela`, `tn_cd3` | TN ⇒ menor 3×3 de cada janela ≥ 0 ⇒ cD₃ ≥ 0 | aceito |
| `rh_iff_tn`, `nao_rh_de_menor`, `nao_rh_de_janela`, `dinf_iff_tn` | com RH.2: RH ⟺ TN; menor/janela negativa ⇒ ¬RH; D_∞ = 0 ⟺ TN | aceitos; RH.2 fechado (`ATK.MapaLacunas.rh_edrei := ATK.XiCresc.tn_de_rh`), versões incondicionais `ATK.MapaLacunas.rh_iff_tn`, `nao_rh_de_menor`, `nao_rh_de_janela` |
| RH.1 `RH_TN` | TN(aₙ) | PROOF_REQUIRED |
| RH.2 `RH_Edrei` | RH ⇒ TN | CLOSED_MATH (`ATK.MapaLacunas.rh_edrei := ATK.XiCresc.tn_de_rh`, 3 axiomas padrão) |
| RH.3 `RH_CD3` | cD₃ ≥ 0 em toda janela | PROOF_REQUIRED; necessário para RH.1, não suficiente; observado n = 0…40 |
| RH.4 `RH_DInf` | D_∞ = 0 | PROOF_REQUIRED |

`ATK.HerancaRH.herdado_toeplitz_tn` (TN vindo da prova externa grh-lean) **não** é usado.

## Beal

| Elo | Estado |
| --- | --- |
| `beal_de_caixas`, `O2_iff_caixas` | aceitos |
| `caixa4` (nenhum contraexemplo com bases e expoentes ≤ 4, `decide +kernel`) | aceito: testemunha parcial |
| Beal.1 `Beal_Caixas` (todas as caixas) | PROOF_REQUIRED |

## NS

| Elo | Estado |
| --- | --- |
| `ns_dado_pequeno` (com NS.1, dado pequeno ⇒ enstrofia limitada) | aceito, condicional a NS.1 |
| NS.1 `NS_Desigualdade` (y' ≤ −a y + b y³ no modelo genuíno) | PROOF_REQUIRED |
| NS.2 dados grandes (a própria O3) | OPEN_MATH; a comparação explode acima de b y₀² = a (`ns_regime_acima`) |

## Testemunhas terminais

* `testemunhaFinalRoot rh1 beal1 hns hpnp hhodge hbsd hym : CertificadoFinal …` monta
  `w : FINAL_ROOT` e `w₇` assim que cada elo fechar; o tipo já é checado pelo kernel.
* Parciais construídas: `caixa4`; `ATK.Coexistence.finalRootMathParcial` (RH e Beal em
  `FINAL_ROOT_MATH`).
* Estado do valor de "FINAL_ROOT habitado": (0,0).

## O que falta na Mathlib (revisão 56a0058)

| Linha | Existe | Falta para enunciar a obrigação de forma fiel |
| --- | --- | --- |
| RH | `riemannZeta`, `riemannZetaZeros` (fechado, discreto), não-anulação em Re ≥ 1, Hadamard **três retas**, fórmula de Jensen, ordem de funções | fatoração de Hadamard (produto canônico de funções inteiras de ordem finita); teorema de Edrei/Pólya–Schur para séries inteiras |
| Hodge | esquemas, `AlgebraicCycle/Basic`, variedades diferenciáveis | cohomologia singular/de de Rham racional de variedades projetivas complexas, decomposição de Hodge, classes de Hodge, mapa de classe de ciclo |
| Yang–Mills | espaços de Hilbert, teoria da medida, grupos de Lie | medidas em S′(ℝ⁴), axiomas de Osterwalder–Schrader/Wightman em 4D, construção da teoria de calibre quântica e espectro do hamiltoniano |
| BSD | curvas de Weierstrass, `EllipticCurve`, séries L de Dirichlet | função L de E/ℚ com continuação analítica (modularidade), posto analítico, grupo de Tate–Shafarevich |
| NS | análise de Fourier, derivadas, espaços Lᵖ | Sobolev H¹/H² no toro ou em ℝ³ com estimativas de produto, que dariam NS.1 |
| P vs NP | `TM2ComputableInPolyTime`, modelo L2 do repo | nenhum objeto falta; falta a cota inferior |

## Tentativas que falharam (registradas)

* Contração geométrica de D_N: incompatível com o piso c/log N (já registrado no repo).
* `minor_three_pos_of_gap` nos coeficientes de Ξ: a hipótese 2ac ≤ b² falha para n ≥ 1.
* Ler `Q_B((x−1)(x−3/4)) = −3/512`: o valor correto é 0.
* Certificação `unified` no Railway (deploy 86f89d06): substituída pelo deploy do merge #223.
* Sub-rota polinomial (`a_n ≥ c/(n+b)`, `D_N ≤ (b/(N+b))^c`): incompatível com o piso publicado `D_N ≥ c/log N` (BBLS 2000, Burnol 2002) e com a observação `D_N·log(N+2) ≈ 0,045` estável até N = 1500; refutação só por referência, não interna.
* `RH ⟺ L = 0` NÃO é elo condicional: já é interno (`ATK.NecessidadeRH.rh_iff_iInf_DN`).

## Parâmetros que faltam (`ATK.MissingParameters`)

| Parâmetro | Estado | Restrições aceitas pelo kernel / observadas |
| --- | --- | --- |
| `K` (cota `D_N ≤ K/log(N+2)`) | WITNESS_REQUIRED | `K ≥ D_N·log(N+2)` ∀N (`K_ge`); numericamente `K ≥ D_1·log 3 ≈ 0,943`; um `ParamK` fecha RH (`rh_de_paramK`) |
| `L = inf D_N` | PARAMETER_UNRESOLVED | `0 ≤ L ≤ D_N` ∀N (`L_intervalo`); numericamente `L ≤ D_1500 ≈ 0,00624` |
| `(c, b, N₀)` da contração logarítmica | PARAMETER_UNRESOLVED | sem objeto Lean para `r_N, s_N` ainda (Gram e Schur estão em `GramBaezDuarte` e `numerics/nb_gram.py`) |
| `G_jk` fora da diagonal | já calculado numericamente (fórmula de Vasyunin, `numerics/verify_vasyunin.py`) | sem prova Lean da fórmula |
| Lei uniforme de Beal | WITNESS_REQUIRED | caixas no kernel: 4 (`caixa4`); numericamente sem contraexemplo até 60 |
| `Fᵢ` e cobertura `Aᵢ ∨ Bᵢ` de NS, P vs NP, BSD, Hodge, YM | PARAMETER_UNRESOLVED | sem funcional definido |
| pesos `wᵢ` | escolha livre | `wᵢ = 1` (`pesos_pos`) |

## PR #250 (outro modelo)

`ATK/ResidualFrontier.lean` foi trazido para esta branch e corrigido (2 erros: `div_le_iff₀` com a
ordem dos fatores e `ne_of_gt`); compila, axiomas padrão. `TerminalWitness` e `transfer` repetem
`ATK.ClosureLinks.Outcome` e `transferOutcome`.
