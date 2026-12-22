# E32: cálculo do fator de Tamagawa em 2

**Escopo:** demonstração clássica para a curva racional `E: y² = x³ − x`. A integração desta etapa ao índice de subgrupo usado pelo Lean não foi certificada. Não é um fechamento de BSD.

A equação é mínima em 2: o discriminante é 64, e duas equações de Weierstrass isomorfas têm valorações de discriminante congruentes módulo 12. Como toda equação integral tem discriminante de valoração não negativa, a valoração 6 não pode diminuir.

Escreva E₀(ℚ₂) para o subgrupo dos pontos de redução não singular no modelo minimal. O único ponto singular da redução em F₂ é (1,0): na carta afim a derivada em x se anula somente em x=1, e então y=0. O ponto no infinito é liso. Se x é 2-ádico integral, a equação força y integral; logo esse ponto está em E₀ exatamente quando x é par. Se v₂(x)<0, então 2v₂(y)=3v₂(x), de modo que as coordenadas homogêneas [x/y:1:1/y] reduzem ao ponto no infinito [0:1:0]. Assim, estar fora de E₀ equivale a ter x integral ímpar.

Seja T=(1,0), de ordem 2. Para P=(x,y) fora de E₀, se x=1 então P=T e P+T=O. Caso contrário, pela fórmula da secante:
```text
x(P+T) = y²/(x−1)² − x − 1
       = (x+1)/(x−1).
```
Se x=−1, o valor é zero. Nos demais casos, x−1 e x+1 são ambos pares e diferem por 2. Um tem valoração 1 e o outro tem valoração pelo menos 2. Portanto a razão tem valoração diferente de zero: ou é par ou não é integral. Em ambos os casos P+T está em E₀. Como T não está em E₀ e T=−T, o grupo tem exatamente duas classes laterais, E₀ e T+E₀. Segue c₂=[E(ℚ₂):E₀(ℚ₂)]=2.

## Verificação clássica independente

Mudando x=X+1 e y=Y+X, obtém-se Y²+2XY=X³+2X²+2X. Os coeficientes são (2,2,0,2,0), com b₂=12, b₈=−4, a₆=0 e Δ=64. O passo 4 do [algoritmo de Tate, §7](https://wstein.org/Tables/antwerp/tate/tate.pdf#page=49), válido na característica residual 2, dá tipo III e c₂=2.

## Consequência e fronteira

Todos os fatores ímpares são 1 pelo módulo já certificado. O produto de Tamagawa clássico é 2. Isso reduz o lado aritmético da fórmula refinada a Ω_E · #Sha(E) / 8, usando a torção de ordem 4 e o regulador de posto zero igual a 1. A finitude de Sha e a igualdade com o termo líder não decorrem deste cálculo.

Para integrar ao Lean ainda é preciso provar, no modelo local minimal escolhido por `fatorTamagawa`, que o subgrupo de pontos de redução lisa corresponde a E₀ da equação explícita, e transportar a decomposição em duas classes. Não se atribui a esta nota o certificado Lean dos primos ímpares.
