# W06_LCPB · BSD de posto baixo: alinhar a função L
**Alvo.** A [ponte B6](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/Conditional/BSD.lean) exige igualdade dos postos para curvas de posto analítico no máximo um. Mordell–Weil foi verificado; não é a igualdade dos postos. O modelo deve usar a continuação da L genuína.

**Estimativa verificável em texto, reutilizando os coeficientes.** Pela [cota de Dirichlet do projeto](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/BSDDirichletBound.lean), \(|a_n|\le n^2\), com \(a_1=1\). Em \(s=4\),
\[
|L(E,4)-1|\le\sum_{n\ge2}n^{-2}\le\tfrac14+\sum_{n\ge3}\frac1{n(n-1)}=\tfrac34.
\]
Logo \(|L(E,4)|\ge1/4\). Toda continuação inteira genuína coincide ali com a série de Dirichlet e não é identicamente nula. O teorema da identidade fornece ordem central finita; não dá a ordem em \(s=1\) nem a existência de continuação.

**Próximo termo faltante.** Transportar e verificar os resultados de posto analítico \(0\) e \(1\) para as mesmas curvas, continuação e ordem do modelo. Não tomar como posto analítico o valor de preenchimento usado pelo código quando a continuação não existe.

## Demonstração individual verificada no Lean

O kernel verificou para a função L genuína do ATK \(\|L(E,4)-1\|\le3/4\) e \(\|L(E,4)\|\ge1/4\), inclusive o transporte da segunda desigualdade para toda continuação inteira compatível. A prova aplica uma série telescópica à cauda e usa a normalização \(a_1=1\). Nenhuma existência de continuação nem igualdade de postos é inferida.

[Fonte Lean](source/W06_BSDLValueFour.lean) · [Relatório de axiomas](source/W06_BSDLValueFour.log).

## Uso no livro de postos altos

O [transporte W06 + W07](W07_LCPS.md#transporte-real-sem-assumir-w08) reúne os dois ramos na afirmação clássica de posto. O termo de Mordell–Weil já demonstrado é reutilizado nesse transporte. A igualdade de posto baixo continua como entrada, não como resultado produzido pelo transporte.
