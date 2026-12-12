# W04_LRAC · Hodge clássico: quatro provas geométricas
**Alvo.** [LRAC](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/GeneratingLaws/LRAC.lean) coincide com os [casos conhecidos do modelo de Hodge](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/Conditional/Hodge.lean), \(p\le1\) ou \(p\ge d-1\) em dimensão \(d\).

**Termo matemático no modelo clássico.** Em codimensão zero, use as componentes conexas. Em codimensão um, use o teorema de Lefschetz \((1,1)\) com coeficientes racionais. Em codimensão \(d-1\), para \(d\ge2\), aplique o inverso de \(h^{d-2}\smile-:H^2\to H^{2d-2}\), que é um isomorfismo de Lefschetz forte. A inversa leva a classe racional \((d-1,d-1)\) a uma classe racional \((1,1)\); escreva-a como classe de divisor e intersecte com \(h^{d-2}\). Para \(p=d\), use pontos em cada componente; para \(p>d\), a coomologia é zero. Se \(d=1\), \(p=d-1\) já é o caso zero. Referência: [descrição de Deligne](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf).

**Parte aceita pelo kernel.** O módulo anexo monta essas quatro entradas no tipo real de B5. Também dá um contraexemplo à inferência a partir da interface abstrata sozinha. O contraexemplo é deliberadamente um modelo de brinquedo, não de geometria algébrica.

**Próximo termo faltante.** Instanciar e verificar a coomologia, a classe de ciclo e os teoremas geométricos no modelo fiel. Não registrar os quatro argumentos como axiomas.
