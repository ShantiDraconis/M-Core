# W07_LCPS · BSD de posto alto: duas desigualdades, uma curva
**Alvo.** [O6](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/Conditional/BSD.lean) exige igualdade dos postos na região \(2\le r_{\rm an}(E)\). Fixe a mesma curva, o grupo de pontos racionais e a mesma continuação genuína nos dois lados. Use W06 para o teste de não identicidade da continuação, não como prova de \(r_{\rm an}\ge2\).

**Composição em texto.** Para cada curva de posto analítico alto, se \(r_{\rm alg}(E)\le r_{\rm an}(E)\) e \(r_{\rm an}(E)\le r_{\rm alg}(E)\), a antissimetria em \(\mathbb N\) dá igualdade. A finitude pela rota Mordell–Weil e a não identicidade da continuação justificam o uso de postos naturais, quando a continuação existe. Para combinar com posto baixo, faça a divisão exaustiva \(r_{\rm an}\le1\) ou \(2\le r_{\rm an}\); isso não prova nenhum dos ramos.

**Restrição adicional demonstrável.** Se a continuação completada genuína satisfaz \(\Lambda(1+t)=\varepsilon\Lambda(1-t)\) e o fator de completamento não tem zero nem polo em \(1\), escreva \(\Lambda(1+t)=c t^r+O(t^{r+1})\) com \(c\ne0\). Comparar os termos líderes dá \(c=\varepsilon(-1)^r c\). Portanto no ramo alto, \(\varepsilon=1\) exige posto analítico par \(\ge2\) e \(\varepsilon=-1\) exige posto analítico ímpar \(\ge3\). Isso usa a equação funcional genuína, não a igualdade BSD, e não determina o posto algébrico.

**Próximo termo faltante.** Demonstrar as duas desigualdades universais no modelo genuíno. A equivalência de decomposição não é um produtor: mesmo um W06 perfeito não preencheria o ramo alto.

## Demonstração individual verificada no Lean

O kernel verificou o cancelamento exato do coeficiente líder não nulo: \(c=\varepsilon(-1)^r c\) implica \(\varepsilon=(-1)^r\). Também verifica que, sob o sinal negativo e \(r\ge2\), o posto não pode ser 2. Estes termos recebem a igualdade de líderes, que deve ser obtida da equação funcional genuína; não provam a igualdade BSD dos postos.

[Fonte Lean](source/W07_LeadingSign.lean) · [Relatório de axiomas](source/W07_LeadingSign.log).
