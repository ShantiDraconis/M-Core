# Mapa de evidências por linha — o que já está provado e o que é o passo final

Fontes: `scripts/obligations.json`, `audits/auditoria_axiomas.tsv` (7135 teoremas, todos só com
axiomas padrão), `scripts/terminal_gates.json`. Contagens por prefixo de módulo (aproximadas, por
nome). Auditor NÃO rodado. Nenhuma linha fecha; este mapa só localiza o passo que falta.

| Linha | Já provado no kernel (evidência) | Passo final que falta |
|---|---|---|
| P vs NP | B4 `PROVADA_NO_KERNEL`: `SAT ∈ NP` (`SATemNP.sat_em_NP`) e toda L ∈ NP reduz a SAT por Karp em tempo polinomial (`CookLevinNP.red_SAT`) sobre o modelo genuíno (~825 teoremas: SATemNP, CookLevin*, ComposicaoTM2, ModeloPNP). L2 `CLOSED`. | O4 `SATNotInP`. Dado B4, é equivalente a P ≠ NP. O que há: Shannon (família fora de P/poly, não construtiva) e cota linear explícita; falta cota superpolinomial para uma família em NP. |
| RH | B9 Bohr–Landau incondicional (`BohrLandau`, `BL*`); `NecessidadeRH.rh_iff_DN`; Báez-Duarte (~300 teoremas: GramBaezDuarte, NecessidadeBD, BaezDuarteBridge). | O1m: `Tendsto DN atTop (𝓝 0)`, equivalente a RH. B10 (N(T)) segue `PUBLICADA_NAO_FORMALIZADA`. |
| Beal | B2 parcial: `flt_iff_primos_ge_cinco` (FLT ⇔ FLT(p), p ≥ 5), FLT(3) e FLT(4) na Mathlib; Fermat 17 e 19, Germain–Legendre (~1240 teoremas). | O2 `ExclusaoResidualFinal` (equivale a Beal). A ponte B2 (FLT, p ≥ 5) é resultado já conhecido; pela regra "só teoremas novos" não entra como trabalho do ATK. |
| BSD | L4 parcial: `ClayBSD` sobre `WeierstrassCurve.LSeries` da Mathlib, `continuacao_unica`, `zero_iff_posto_pos`, `modeloPosto` (~336 teoremas, Mordell–Weil por corpos e números). | Fechar L4 (continuação analítica geral) e O6 (ord = posto), O7 (Ш e fórmula refinada). |
| NS | L1 `CLOSED` (`LigacaoNS.clayA_iff`, 22); base de Leray L2, Fourier, Galerkin (~86). | O3 `EnstrophyAPrioriBound` (lacuna G1–G4). |
| Hodge | L3Base: estruturas de Hodge racionais, `IsHodgeClass`, métricas de Kähler locais (~83: BaseHodgeLinear, HodgeOficial, HodgeToro). | L3 completo (variedades projetivas complexas, `NAO_EXISTE_NA_MATHLIB`) e O5. |
| YM | L5Base: Minkowski, Poincaré, estrutura Wightman (~121: YMToy, L5Base, YMSemGap, F1YM). L5 é `NAO_EXISTE_NA_MATHLIB` (corrige "ausente da tabela"). | L5 (teoria de fato, não a sombra `YMNucleo`) e O8 (`ConstructiveYM4D` com gap). |

## Leitura
- Em P vs NP, a linha inteira se reduz, com prova no kernel, a UM enunciado: `SAT ∉ P`. É o caso
  com a menor distância entre evidência e fechamento, e esse enunciado é P ≠ NP.
- Em RH, o resultado incondicional provado (Bohr–Landau) dá densidade dos zeros perto da reta crítica,
  não RH; o passo final é a estimativa `DN → 0`.
- Hodge, BSD e YM dependem antes de ligações que a Mathlib não tem; o trabalho de L3, L4 e L5
  é formalização de enunciado fiel e tem fim; os produtores seguem abertos.
- Nenhum produtor é fechado por esta lógica. Fechar exige um teorema novo certificado pelo kernel.
