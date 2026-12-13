# Riemann: cronologia e dependências da prova no M-Core

## Atribuição das contribuições do projeto

**Tiago Paschoalatto Fagliari (Shanti Draconis)** · [ORCID 0009-0006-6874-3910](https://orcid.org/0009-0006-6874-3910). O [registro de citação do M-Core](../CITATION.cff) identifica Tiago como autor do projeto. As contribuições abaixo são atribuídas ao desenvolvimento no M-Core, sem reivindicar autoria exclusiva de toda a cadeia, invenção do método clássico de Gram ou uma prova independente de RH.

| Registro no Git | Contribuição documentada | Limite |
| --- | --- | --- |
| [21/09/2026](https://github.com/ShantiDraconis/m-core-riemann/blob/ad3011f14bdab32161205e053fa925bc8c851ad4/research/r2/DNLimitZeroAttack.md#L351-L393) | Formulação do alvo quantitativo e investigação de aproximantes concretos na rota do projeto. | O alvo é enunciado; não está demonstrado. |
| [04/10/2026](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/R0/ConcreteGramLogRate.lean#L81-L153) | Desenvolvimento do módulo da rota de Gram: coeficientes ótimos, identidade de energia e transporte da cota. | O transporte recebe a cota quantitativa. A [reprodução posterior](https://github.com/ShantiDraconis/m-core-riemann/tree/02895511efde3212d7ec4be36a20200027a76246/audit/ConcreteGramLogRate) corrige problemas de compilação sem suprir essa hipótese. |
| [22/10/2026](https://github.com/ShantiDraconis/M-Core/commit/ae84a2105a0e76e63ceabe7daeba112d250d039d) | Registro dos cálculos da rota de Gram até N=8000. | Evidência finita; o commit registra assistência de Claude. |
| [21/11/2026, Gram por blocos](https://github.com/ShantiDraconis/atk-riemann-public/commit/e797387accbb99301a6cf3ede10e4a332170c56f) e [déficits assinados](https://github.com/ShantiDraconis/atk-riemann-public/commit/b01ac4e83625d4cdff722f2f52f591232b1fa033) | Reduções que especificam quais ganhos bastariam para obter uma cota global. | Não demonstram a estimativa para os blocos concretos. |

**Crédito externo.** O critério clássico é de [Báez–Duarte](https://arxiv.org/abs/math/0202141), na linha de Nyman e Beurling. O relatório numérico credita as fórmulas de entradas a Vasyunin e à literatura que cita. A integração externa é creditada separadamente ao trabalho referenciado em `lsernau/grh-lean`, cujo README credita a base a Levent Alpöge com Claude. A assistência de IA registrada nos commits deve ser preservada nas citações do desenvolvimento. As datas acima são de revisões recuperadas, não declarações da primeira divulgação pública nem de prioridade sobre resultados alheios.

**Como citar:** para a autoria do projeto, use [`CITATION.cff`](../CITATION.cff). Para uma contribuição específica, cite também a linha da tabela, o arquivo e a revisão que contêm o resultado.

## O que está documentado antes

O [commit `7c86ce7`](https://github.com/ShantiDraconis/m-core-riemann/commit/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b) tem data de **4 de outubro de 2026** no histórico Git. Ele documenta o desenvolvimento da rota de Gram no M-Core antes da revisão externa específica abaixo. A data do commit é um registro de histórico, não uma verificação independente de quando ele se tornou público.

No [especialista de Gram, linhas 81–109](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/R0/ConcreteGramLogRate.lean#L81-L109), o arquivo constrói `optimalGramCoeff` e estabelece a identidade da energia reduzida e as equações normais dos coeficientes. O passo quantitativo nas [linhas 112–150](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/R0/ConcreteGramLogRate.lean#L112-L150) **recebe** `h : ConcreteUniformLogDNBound`. Na linha 145, o passo decisivo é `exact hDN N`: a cota é usada, não demonstrada por essa construção.

A equivalência qualitativa entre a aproximação de Nyman–Beurling e RH está no [trabalho publicado de Báez–Duarte](https://arxiv.org/abs/math/0202141). O crédito documentado aqui é pela elaboração da rota de Gram e sua formalização no projeto, não pela criação desse critério.

## O que a revisão externa faz

O [commit `72fead10`](https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207) tem data de **25 de novembro de 2026**. O [README dessa revisão](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md#L5-L16) atribui a base a Levent Alpöge com Claude e descreve a versão mais curta como trabalho em colaboração. O [guia da prova](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md#L7-L15) descreve uma rota de formas, reticulados e uma desigualdade que leva à não anulação de funções L de Dirichlet, não a produção de uma taxa para a aproximação de Nyman–Beurling.

O [ponto de entrada](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Main.lean#L1-L17) é literalmente `New.zeta_zeros_on_line New.grh`; a [declaração de `New.grh`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L230-L259) tem como alvo a não anulação à direita da linha crítica. A revisão se descreve como verificada por máquina; isso não equivale a uma afirmação de aceitação científica independente.

## Sentido real da integração

O [terminal do M-Core](https://github.com/ShantiDraconis/M-Core/blob/0d4330a4dea7c9d2047ac2f382cec006d815aca8/atk-kernel/ATK/Terminal/RH.lean#L26-L39) importa `Main` e começa com `_root_.riemannHypothesis`. Aplica a equivalência local no sentido **RH externa → limite de D_N igual a zero** e, para o terminal, volta no sentido **limite zero → RH**. O próprio [cabeçalho do terminal](https://github.com/ShantiDraconis/M-Core/blob/0d4330a4dea7c9d2047ac2f382cec006d815aca8/atk-kernel/ATK/Terminal/RH.lean#L8-L17) documenta esse sentido.

Conclusão desta comparação: os registros sustentam a anterioridade do **desenvolvimento de uma rota de Gram no M-Core**, não a anterioridade de uma prova completa de RH. O repositório externo fornece ao M-Core uma prova candidata para o terminal final; **não há, nas cadeias inspecionadas, evidência de que ele tenha completado ou usado a cota da rota de Gram do M-Core**. Um mesmo enunciado final e técnicas genéricas em comum não demonstram dependência. Esta comparação verifica as revisões e as entradas nomeadas; não é uma auditoria de todos os arquivos ou de todas as rotas históricas.

## Mapa completo de ConcreteGramLogRate.lean

O arquivo formaliza uma caracterização da cota quantitativa de D_N por equações normais finitas e pela energia da melhor aproximação. Fixados os geradores `rho_i` e o alvo `chi`, escreva `G_ij = ⟨rho_i,rho_j⟩` e `b_i = ⟨chi,rho_i⟩`. O erro quadrático tem a forma `‖chi‖² − 2 cᵀb + cᵀGc`. Para um vetor que satisfaz `Gc=b`, a expressão se reduz a `‖chi‖² − cᵀb`. Para o vetor ótimo do arquivo, isso vale exatamente D_N.

| Linhas | Peça | O que entrega |
|---|---|---|
| [1–9](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/R0/ConcreteGramLogRate.lean#L1-L9) | Imports e namespace | Liga a fronteira quantitativa, a normalização de chi e a identidade de energia. |
| [11–31](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/R0/ConcreteGramLogRate.lean#L11-L31) | `ConcreteGramLogRate` | Define o certificado com K≥0, coeficientes por N, equações normais e desigualdade uniforme. Definir esse tipo não prova que ele é habitado. |
| [33–79](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/R0/ConcreteGramLogRate.lean#L33-L79) | `toUniformLogDNBound` | Da desigualdade incluída no certificado, deriva a cota de D_N. Não cria a desigualdade. |
| [81–105](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/R0/ConcreteGramLogRate.lean#L81-L105) | `optimalGramCoeff`, energia e normalidade | Escolhe um vetor ótimo via `Classical.choose` e recupera as duas propriedades do teorema de existência. É existência e escolha não computável, não um algoritmo para calcular os coeficientes. |
| [107–145](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/R0/ConcreteGramLogRate.lean#L107-L145) | `uniformLogDNBound_to_ConcreteGramLogRate` | Usa o vetor ótimo para converter a cota assumida de D_N em certificado de Gram. Linha 145: `exact hDN N`. |
| [147–159](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/R0/ConcreteGramLogRate.lean#L147-L159) | Equivalência final e auditoria | Equivale a existência do certificado de Gram à cota uniforme; os cinco comandos `#print axioms` pedem a auditoria, não são sua saída. |

### Fontes das peças

- [`HardFrontier.lean`](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/R0/HardFrontier.lean#L11-L33): define a obrigação `ConcreteUniformLogDNBound` e fornece o transporte condicional ao terminal da rota.
- [`LogMajorantFinalProducer.lean`](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/NB/LogMajorantFinalProducer.lean#L7-L40): define o majorante `K / log(N+2)` e prova que ele tende a zero. Falta mostrar que o erro real fica abaixo dele para algum K uniforme.
- [`ChiNorm.lean`](https://github.com/ShantiDraconis/atk-riemann-public/blob/fe83a2cc3b1106a0f0851c8844ef2e0bf25e29db/branches/m-core-riemann/open-math_rh-gap-20261004/lean/MCore/RH/R0/ChiNorm.lean#L25-L57): normaliza `‖chi‖²=1`. O caminho importado retornou 404 na revisão `7c86ce7`; o código foi localizado em um snapshot público separado. Isso não demonstra que o checkout original é compilável sem recuperar a dependência.
- [`GramEnergy.lean`](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/NB/GramEnergy.lean), [`GramNormalEquations.lean`](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/NB/GramNormalEquations.lean) e [`CoefficientEndpoint.lean`](https://github.com/ShantiDraconis/m-core-riemann/blob/7c86ce7f9e0210527eb29666ac5e44eaad11bf9b/lean/MCore/RH/NB/CoefficientEndpoint.lean): fornecem a energia, a existência dos coeficientes com equações normais e o transporte pela aproximação por coeficientes.
- [Pacote histórico G02](https://github.com/ShantiDraconis/-m-core-mathematical-core/blob/488054babf8b83fea4bc5c978a7a12369c9c6fda/Formalization/Riemann/Recovered/G02-SourceBundle.md): reúne outras formas da mesma fronteira, separadas dos imports diretos acima.

Inspeção estática da fonte e de seus elos nomeados. Não houve recompilação nova da revisão histórica, nem foi localizado aqui um termo independente para a estimativa quantitativa.
