# Inventário dos sete (22/12/2026)

Ponto de partida: os enunciados que já existem no M-Core e as rotas abertas. Nada aqui fecha um `w_i`.
Kernel: Lean 4.35.0, Mathlib 56a0058, lake build local. Hashes em `registro/ENUNCIADOS_CONGELADOS.json`.

## Enunciados (reaproveitados, não recriados)

| w_i | Enunciado no kernel | Fidelidade | Estado do w_i |
| --- | --- | --- | --- |
| w_RH | `EnunciadosOficiais.RH = RiemannHypothesis` (Mathlib) | fiel | PROOF_REQUIRED |
| w_PNP | `LigacaoPNP.PneNP : classeP ≠ classeNP` (FinTM2, tempo polinomial) | fiel | PROOF_REQUIRED |
| w_NS | `ClosedMathReal.NSReal` (dado de Schwartz, solução C^∞ global, energia limitada) | fiel a (A); ¬(A) é (C); (B)/(D) periódicos fora | PROOF_REQUIRED |
| w_YM | `YMOficial.YMClay Corr` (Wightman, não trivial, gap Δ > 0) | paramétrico em `Correspondencia` | WITNESS_REQUIRED (correspondência) |
| w_BSD | `BSDRefinada.ClayBSDCompleto` (L-série da Mathlib pelo modelo minimal, posto de Mordell–Weil) | fiel | PROOF_REQUIRED |
| w_Hodge | `HodgeOficial.HodgeOficial C` (H^{2p} singular racional, ciclos da Mathlib) | paramétrico em `ConstrucoesHodge` | WITNESS_REQUIRED (construções) |
| w_Beal | `Conditional.Beal.BealConjecture` | fiel | PROOF_REQUIRED |

Correção ao pedido anterior: não faltam cinco enunciados. Cinco já são fiéis e estavam no repo. Faltam dois objetos: as construções de Hodge e a correspondência de YM.

## Arquivo terminal (reaproveitado e estendido)

`ATK/TerminalObligationAudit.lean` (do PR #250) agora tem `seteEnunciados`, `FINAL_ROOT_SETE`, `obrigacoes` (os sete w_i nomeados com estado), `nenhuma_fechada`, `cinco_fieis`, `final_root_sete_classico` (o tipo é habitado classicamente, logo o tipo sozinho não certifica nada) e `assembleSete`. Sem `sorry`, sem axioma novo.

## Outros repositórios

- `millennium-hodge-classical` (Lean 4.12): `DeRham.lean`, `Comparison.lean`, `KahlerManifoldsClassical.lean` são marcadores (`True`, estruturas vazias, `exteriorDerivative` constante), com `sorry`/`axiom` em 7 arquivos. Não reaproveitável; o `HodgeOficial` do M-Core é a base.
- Levantamento colado (90 manifestos Lake): conferido contra `universal/GLOBAL_LAKE_MANIFEST_DISCOVERY.json` no #250. São 23 repositórios (não 24) e 90 caminhos distintos; o próprio arquivo diz "indexed search results, not exhaustive". Estado de cada entrada: BUILD_EVIDENCE_UNVERIFIED.

## Correções feitas nesta rodada

- `ComplementaryBounds.lean` (#250): `pow_eq_zero` não existe nesta Mathlib; trocado por `(pow_eq_zero_iff two_ne_zero).mp`.
- `build_all_lean.sh` (#250): exclui os 3 módulos que importam grh-lean (regra: só referência).
- Workflow `terminal-exhaustive-build.yml`: disco, cache com fallback, concorrência, sem `lake clean` por padrão. O Actions do repo está em `startup_failure` em todos os workflows desde 25/11.
- SD001Geometry: correção já aberta no PR #253.

## O que falta para Hodge e YM terem enunciado fiel

Hodge: (1) X(ℂ) com a topologia clássica a partir da imersão em ℙᴺ, e independência da imersão; (2) formas diferenciais e cohomologia de de Rham em variedades complexas, comparação com a singular; (3) tipo (p,q) e a classe de ciclo. Nenhum dos três existe na Mathlib 56a0058 (há homologia singular; não há de Rham nem analitificação).

YM: o texto do Clay não define "corresponde a Yang–Mills clássico"; a forma fiel possível é fixar a correspondência por axiomas de Osterwalder–Schrader com o funcional de Yang–Mills como limite de escala. É decisão de enunciado, a ser congelada com hash quando escrita.

## Elo Beal.1: caixas no kernel

- `ATK/BealCaixasReflexao.lean`: verificador booleano `chk B` com prova de correção `chk_correto`; `caixa10 : bealCaixa 10` (bases e expoentes ≤ 10), axiomas padrão. Antes: `caixa4`.
- Tentativas que falharam: `decide +kernel` direto sobre `caixaDec 8` estoura a memória do ambiente; por reflexão, `B = 14` também estoura. O elo continua PROOF_REQUIRED: caixas finitas não dão a lei uniforme.

## Elo RH.3: variante fortalecida refutada

- `ATK/RHCD3Insuficiente.lean`: a sequência `1, 6, 6, 3` tem `cD₃ ≥ 0` em toda janela (mesmo formato de `ObligationChains.janela`) e é log-côncava, mas `1 + 6x + 6x² + 3x³` não tem três raízes reais (discriminante mônico `-17/3`). O primeiro menor de Toeplitz negativo é de ordem 4 (`-216`). Teorema `cd3_nao_suficiente`, gate PASS, axiomas padrão.
- Leitura: `RH_CD3` é necessário para `RH_TN` e não fecha RH sozinho; qualquer rota por RH.3 precisa de informação de ordem ≥ 4 ou da estrutura específica dos coeficientes de Ξ. Já refutadas antes no repo: uma janela isolada (`XiTP.strict_logconcavity_not_sufficient_three`) e o modelo de comparação de NS (`NSExplosao.explosao_comparacao`).

## YM: correspondência fixada por Osterwalder–Schrader (decisão do titular, 22/12/2026)

- `ATK/YMOsterwalderSchrader.lean`: `YM_OS` = para todo grupo de calibre compacto simples `G ≤ U(N)` (fechado, conexo, não abeliano, sem normal fechado conexo próprio) e a Haar de probabilidade, existe `W` (funções de Schwinger, OS0 no tipo) que é limite contínuo da rede de Wilson com o observável `Oₓ = Σ_{μ<ν}(1 − Re tr U_{μν}/N)`, satisfaz OS1–OS3, é não gaussiana (cumulante de ordem ≥ 3 ≠ 0) e tem lacuna euclidiana `Δ > 0`.
- Testes no kernel: a família nula satisfaz OS1–OS3 e a lacuna, mas é gaussiana (`nula_gaussiana`); `densidade_um`.
- Congelado em `registro/ENUNCIADOS_CONGELADOS.json` (12 definições novas; as 17 anteriores com hash inalterado).
- Ponte OS → Wightman (`YMNucleo`): teorema de reconstrução de Osterwalder–Schrader mais a passagem de `G` à álgebra de Lie; PROOF_REQUIRED, não assumida.
- `TerminalObligationAudit`: `seteEnunciadosOS`, `FINAL_ROOT_SETE_OS`; w_YM passa a PROOF_REQUIRED com enunciado fiel (`seis_fieis`).

## Hodge, objeto 1: X(ℂ) com a topologia clássica

- `ATK/HodgeAnalitico.lean`: `PN N = ℙᴺ(ℂ)` com a topologia quociente de `ℂ^{N+1} ∖ 0`; `Zeros I` (zeros dos homogêneos de `I`, independentes do representante: `eval_smul_homog`, `mem_zeros_mk`); `XC I : TopCat`. Teoremas: `isClosed_zeros`, `compactSpace_PN`, `compactSpace_XC`. Gate PASS.
- Hausdorff de `ℙᴺ(ℂ)` provado (`t2Space_PN`: a projeção `v ↦ v v*/‖v‖²` é contínua e injetiva). Falta neste objeto a ponte com o esquema (imersão fechada em `Proj` ↔ ideal homogêneo), ausente da Mathlib.
- Objetos 2 e 3 (de Rham em `X(ℂ)` com comparação com a singular; classe de ciclo) exigem estrutura de variedade complexa em `ℙᴺ(ℂ)` e formas diferenciais em variedades, também ausentes. Não iniciados nesta rodada.

## Elos RH.1, RH.2, RH.4, NS.1: variantes fortalecidas

- `ATK/ElosFortalecidos.lean` (gate PASS):
  - RH.2 sem gênero refutada: `e^{w²}` não tem zeros, tem coeficientes `≥ 0` e o menor `[[c₁,c₀],[c₂,c₁]] = −1`; a ponte RH.2 precisa da hipótese de gênero (Hadamard/Edrei), não só da localização dos zeros (`rh2_sem_genero_refutado`).
  - RH.4 finito refutada: `¬ ∃ N, D_N = 0` (`rh4_finito_refutado`, de `RelacionalDN.DN_pos`).
  - RH.1: só a variante estrita (todas as entradas > 0), que falha trivialmente (`toep_nao_estrita`); nenhuma variante fortalecida informativa encontrada.
  - NS.1: a variante "NS.1 controla dados grandes" já estava refutada (`NSExplosao.explosao_comparacao`); nenhuma nova.

## RH.3 em ordem ≥ 4

- `ATK/JanelasOrdemK.lean` (gate PASS): janelas `k×k` contíguas como menores de `toep aXi`; `tn_janelaK` (RH.1 ⇒ todas ≥ 0), `nao_rh_de_janelaK` (com RH.2, uma negativa refuta RH), elo `RH_CDk k`.
- Observado (CONVERGING): `numerics/xi_janelas_ordem4_6.json`, janelas de ordem 4, 5 e 6 positivas em n = 0–40 (dps 80); 3000 menores gerais de ordem 4 (índices < 24) sem negativo.
- Sem prova no kernel da positividade para todo n: exige cotas certificadas dos coeficientes de Ξ (integrais), não disponíveis.

## Beal.1: lei uniforme parcial

- `ATK/BealUniforme.lean` (gate PASS): para **todas as bases**, Beal vale (sem solução) quando `3` ou `4` divide os três expoentes (`beal_familia`), via `fermatLastTheoremThree` e `fermatLastTheoremFour` da Mathlib. Lema geral `sem_solucao_de_flt`.
- Falta: ternos cujo mdc não é múltiplo de 3 nem de 4, como `(3,3,4)`, `(3,4,5)`, `(5,5,5)`. Elo continua PROOF_REQUIRED.

## Estado dos w_i (TerminalObligationAudit, 22/12)

RH, PNP, NS, YM (forma OS), BSD, Beal: PROOF_REQUIRED com enunciado fiel. Hodge: WITNESS_REQUIRED (X(ℂ) construído; de Rham e classe de ciclo faltam). `nenhuma_fechada`, `seis_fieis`. FINAL_ROOT_CLASSICAL 0/7.

## Hodge, objeto 1b: ℙᴺ(ℂ) como variedade complexa

- `ATK/HodgeCartas.lean` (gate PASS): abertos afins `Uᵢ`, cartas `coord i` / `secao i` como `OpenPartialHomeomorph`, `ChartedSpace (Fin N → ℂ) (PN N)`, transições holomorfas (`contDiffOn_transicao`) e `isManifold_PN : IsManifold 𝓘(ℂ, ℂᴺ) ω (PN N)`.
- Próximo: X(ℂ) como subvariedade complexa (precisa da lisura do esquema traduzida em posto do jacobiano dos geradores de I), depois formas diferenciais e de Rham sobre variedades (ausentes da Mathlib).
