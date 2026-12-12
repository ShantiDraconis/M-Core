# W05_LDAR · Hodge residual: detector explícito e transporte
**Alvo.** [LDAR](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/GeneratingLaws/LDAR.lean) demanda algebraicidade universal nas codimensões intermediárias. A rota geométrica em dimensão quatro busca, para toda classe primitiva racional \(r\ne0\), uma superfície \(Z\) com \(Q(r,[Z])\ne0\).

**Cálculo exato.** Para \(X=\mathbb P^2\times\mathbb P^2\), use \(a^3=b^3=0\), \(\int a^2b^2=1\) e \(h=a+b\). As equações de primitividade de \(x a^2+yab+z b^2\) são \(x+y=y+z=0\). Logo o vetor é \(xg\), com \(g=a^2-ab+b^2\). A superfície \(\mathbb P^2\times\{p\}\) tem classe \(b^2\) e \(Q(xg,b^2)=x\ne0\) para toda primitiva não nula. Sua correção é \(g/3\): a forma dá \(Q(g,g)=3\) e o passo de Gram recupera \(xg\). O código anexo verifica as identidades racionais; a identificação com a coomologia e a classe de ciclo é geométrica, não foi formalizada nesse módulo.

**Família já coberta em texto.** Se \(f:S\times T\to X\) for dominante genericamente finito e \(H^{2,0}(S)=0\), o argumento anterior da coleção mostra que no produto as classes de grau quatro são algébricas via Künneth, divisores e Lefschetz forte. Puxe \(r\), realize \(f^*r\) por um ciclo e devolva o ciclo por \(f_*/\deg f\). Sua classe é \(r\), portanto detecta \(r\) por positividade.

**Próximo termo faltante.** Produzir detectores em todos os casos do modelo original. A família acima não cobre todo \(X\) nem todas as dimensões.
