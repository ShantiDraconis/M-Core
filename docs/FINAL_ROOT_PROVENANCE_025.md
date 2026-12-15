# Trilha de pesquisa do lote 025

Este registro liga as declarações do [teste de tipos](https://github.com/ShantiDraconis/M-Core/blob/976198e0b42d1e9ec7c6fb1fb364dc777adfdc53/atk-kernel/gate/MinimalTargets.lean#L22) e do [certificado do lote 025](https://github.com/ShantiDraconis/M-Core/blob/f384d476b578c62f58c17a1b9b39f5842c55d6e2/docs/FINAL_ROOT_CERTIFICATES_RH_025.json) ao histórico ShantiDraconis. Datas em UTC são as registradas no GitHub. Cada data é de uma evidência localizada, não uma afirmação de primeira descoberta nem de autoria individual. Comparação estática de fontes e blobs; não foi executada nova compilação.

## RH — `ATK.Terminal.RH.produtor_vazio` e `riemannHypothesis`

- [23/09/2026 00:36:44Z · `f254053f1b8186f6c3ff2ac38a631ca847d5a583`](https://github.com/ShantiDraconis/M-Core/blob/f254053f1b8186f6c3ff2ac38a631ca847d5a583/imports/final-proof/RIEMANN/ad3011f1/research/r2/DNLimitZeroAttack.md#L351): redução da rota Gram a uma cota de aproximação. O próprio documento não emite um teorema de RH.
- [14/10/2026 01:02:10Z · `cca5d4b59ee734c22f5a45c31664b57a7788fbc5`](https://github.com/ShantiDraconis/M-Core/blob/cca5d4b59ee734c22f5a45c31664b57a7788fbc5/atk-kernel/ATK/ForaDaLinha.lean#L37): `riemann_iff_vazio` demonstra a equivalência entre RH e `IsEmpty ZeroFora`. É o transporte lógico, não um termo de RH.
- [22/10/2026 08:36:07Z · `ba5cde4b588ac7dbfedbe9980b4d5808f934829f`](https://github.com/ShantiDraconis/M-Core/blob/ba5cde4b588ac7dbfedbe9980b4d5808f934829f/pesquisa/rodada3/certificado_D256/D256_certificado.md#L5): certificado intervalar do caso finito `D_256 ≤ 0.00823372`, com a dependência da fórmula de Vasyunin declarada no documento. Não é uma cota decrescente uniforme.
- [Aplicação no arquivo certificado](https://github.com/ShantiDraconis/M-Core/blob/976198e0b42d1e9ec7c6fb1fb364dc777adfdc53/atk-kernel/ATK/Terminal/RH.lean#L1): `ATK.ForaDaLinha.riemann_iff_vazio.mp _root_.riemannHypothesis`. A premissa vem da dependência externa `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, conforme o lote 025. Não foi localizado um termo interno incondicional de mesma conclusão nesta auditoria. Os três registros acima aparecem na conta ShantiDraconis; os dois de outubro incluem créditos a Claude.

## Navier–Stokes B3 — `ATK.NSCriterio.criterio`

- [15/10/2026 02:09:39Z · `b4d87191ff2ee7f28fc76ae15a79faeced2ca7ec`](https://github.com/ShantiDraconis/M-Core/blob/b4d87191ff2ee7f28fc76ae15a79faeced2ca7ec/atk-kernel/ATK/NSCriterio.lean#L228): termo Lean para `EnstrophyBlowupCriterion ATK.LigacaoNS.modeloNS`. O arquivo histórico é idêntico ao da revisão testada: blob `f33c167c6b2ae643a7c98a57d6dc65b70bdf2c30`. O commit registra ShantiDraconis e créditos a Claude Fable 5.1 e Claude Opus 5.5.
- [Tipo exigido no teste](https://github.com/ShantiDraconis/M-Core/blob/976198e0b42d1e9ec7c6fb1fb364dc777adfdc53/atk-kernel/gate/MinimalTargets.lean#L28): `ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS`. É o mesmo resultado B3, não a cota global O3.

## BSD — `ATK.MordellWeilGeral.mordellWeil`

- [15/10/2026 19:06:27Z · `3c33b07151139d0fb183f5d34fdc8d516082062e`](https://github.com/ShantiDraconis/M-Core/blob/3c33b07151139d0fb183f5d34fdc8d516082062e/atk-kernel/ATK/MordellWeilGeral.lean#L277): termo `ATK.BSDInvariantes.mordellWeil_of_fraco mordellWeilFraco`. O arquivo histórico é idêntico ao da revisão testada: blob `a2fa38c96d59300f6eb9b0b51628ad33b52d98ab`. O commit registra Claude como autor e referências a Claude Opus 5.5. Isso documenta a integração no ecossistema, não autoria individual de Tiago nem prioridade sobre o teorema clássico.
- [Tipo exigido no teste](https://github.com/ShantiDraconis/M-Core/blob/976198e0b42d1e9ec7c6fb1fb364dc777adfdc53/atk-kernel/gate/MinimalTargets.lean#L26): `ATK.LigacaoBSD.MordellWeil`. É a mesma ponte de posto finito, não a fórmula completa de BSD.

## Busca pelo termo terminal de RH anterior à divulgação

Corte: 20/11/2026, [divulgação original de Alpöge](https://alpo.ge/remark.pdf). A busca por assinaturas e implicações em candidatos históricos não constitui auditoria exaustiva de todos os refs.

| Rota | Fonte histórica | Obrigação que permanece |
|---|---|---|
| Coercividade LC/TC | [12/12/2025, 7761b29, linhas 104–177](https://github.com/ShantiDraconis/millennium-riemann-classical/blob/7761b2976e50b39015e2200c47d4e9394560c71a/latex/main-paper/solution-unconditional-logic.tex#L104-L177) | TC é o teorema-alvo; a derivação apresentada assume TABP e PIA. O passo final também recebe as premissas espectrais e de positividade. |
| Coercividade em Lean | [13/12/2025, 2bcf5cf](https://github.com/ShantiDraconis/millennium-riemann-classical/blob/2bcf5cf88be20a533ed500ce86f9b35510477829/src/lean/Riemann/CoercivityThreshold.lean) | `targetTC_implies_LC` é uma implicação sobre `SamplingFramework`, não uma testemunha de TC no modelo da zeta. |
| Gram / Báez–Duarte | [27/10/2026, 987a78d, linhas 385–401](https://github.com/ShantiDraconis/M-Core/blob/987a78dc18351717aa91d02250e510bdc3419d39/atk-kernel/ATK/NecessidadeRH.lean#L385-L401) | A equivalência está formalizada. Falta um termo sem premissas residuais de `Tendsto DN atTop (𝓝 0)`; a taxa logarítmica é suficiente, não obrigatória. |
| Monoide de funções L | [11/11/2026, db91159, linhas 987–1007](https://github.com/ShantiDraconis/M-Core/blob/db91159247343cb383ab0b5a6115a3bd0b224e18/atk-kernel/ATK/ZeroClasses/BDMonoide.lean#L987-L1007) | Os lemas para zeta exigem `Teta < σ`; `taxaF_zeta_le` recebe também a taxa `TaxaDNF`. Não produzem a estimativa na fronteira crítica. |

Em 21/11, a revisão [789c284](https://github.com/ShantiDraconis/millennium-riemann-classical/blob/789c2844eed75861356ba0ab7515b4330817f34b/src/lean/Riemann/LogicalClosure.lean#L22-L57), posterior ao corte, também explicita que `riemann_hypothesis_of_LC_chain` toma TC, positividade e contradição espectral como parâmetros. O cabeçalho do teorema não é uma prova fechada do enunciado clássico.

Nenhum desses candidatos fornece um termo terminal independente de RH. A auditoria não importou a prova externa como evidência de anterioridade nem emitiu novo certificado.
