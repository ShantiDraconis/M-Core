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
