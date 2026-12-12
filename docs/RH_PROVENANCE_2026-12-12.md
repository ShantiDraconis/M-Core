# Riemann: cronologia e dependências da prova no M-Core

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
