# RH / G02 — Teste exato para produtores esparsos de coeficientes

Escopo: resultados incondicionais sobre a família de coeficientes da rota de Báez–Duarte. Demonstração em texto; ainda sem certificação Lean. Nenhum dos resultados abaixo demonstra a cota assintótica do problema completo. As potências de dois aqui restringem os **índices dos geradores**, não os pontos de corte dos blocos de SU219/SU220.

Considere `rho_k(t)={1/(kt)}`, `chi=1_(0,1]`, `F=Σ_k c_k rho_k` com suporte finito, `S=Σ_k c_k/k`, `R=chi−F`. [Geradores e indexação no modelo Lean](https://github.com/ShantiDraconis/m-core-riemann/blob/02895511efde3212d7ec4be36a20200027a76246/lean/MCore/RH/R0/RhoConcrete.lean#L14-L32): o índice Lean 0 corresponde a k=1.

## 1. Cota superior não trivial para o problema completo

Para k=1,2, tome `F=2 rho_2−rho_1`. Para t>1, F=0. Na célula `I_m=(1/(m+1),1/m]`, m≥1, as partes inteiras são `floor(m/k)`, a menos de pontos de fronteira, e `F(t)=m−2 floor(m/2)`. Assim F=1 nas células ímpares e 0 nas pares. Como `|I_m|=1/[m(m+1)]`, a soma dos pesos das células ímpares é a série harmônica alternada, igual a log 2. O erro quadrático é a soma dos pesos pares, logo
$$
D_N\le 1-\log 2\qquad(N\ge2).
$$
A desigualdade vem de uma família explícita, mas não decai com N.

## 2. Omissão do gerador 3: piso uniforme mesmo sem cancelar a cauda

Para t>1, R=−S/t, de modo que a contribuição da cauda à energia é exatamente S². Para t em `I_m`, defina `A_m=Σ_k c_k floor(m/k)`. Então `R(t)=1−S/t+A_m`.

Suponha c₃=0, inclusive para a família que só usa os índices 1,2,4,8,… . Para todo k≠3, `floor(1/k)+floor(2/k)=floor(3/k)`, portanto A₁+A₂−A₃=0. Escreva `w_m=|I_m|`, `r_m=(∫_(I_m)R)/w_m` e `μ_m=m(m+1)log((m+1)/m)`, a média de 1/t na célula. Segue
$$
r_1+r_2-r_3=1-C S,\qquad
C=2\log 2+6\log(3/2)-12\log(4/3).
$$
Cauchy–Schwarz primeiro na célula e depois no vetor de três médias dá
$$
\int_0^1 |R|^2\ge\sum_{m=1}^3 w_m r_m^2\ge
\frac{(1-CS)^2}{1/w_1+1/w_2+1/w_3}=
\frac{(1-CS)^2}{20}.
$$
Somando a cauda e minimizando a quadrática em S:
$$
\boxed{\|R\|_2^2\ge S^2+\frac{(1-CS)^2}{20}\ge\frac{1}{20+C^2}>0.}
$$
O piso é aproximadamente 0,04967. Se S=0, o mesmo argumento dá 1/20. Vale para **qualquer** combinação sem rho_3, mesmo que os demais índices sejam todos permitidos. Não se aplica ao espaço completo nem desfaz a ideia de usar pontos de corte diádicos com todos os geradores.

## 3. Condição aritmética necessária para qualquer produtor convergente

Ponha A₀=0 e A_m como acima. A diferença A_m−A_(m−1) é a soma dos c_k sobre k que dividem m. A inversão de Möbius dá, para cada k fixo,
$$
c_k=\sum_{d\mid k}\mu(k/d)\,(A_d-A_{d-1}).
$$
Se uma sequência de aproximantes tem erro L² tendendo a zero, então S tende a zero pela cauda. Cada média de R em uma célula fixa tende a zero por Cauchy–Schwarz. Assim, A_m tende a −1 para cada m≥1, e a expressão anterior força **c_k → −μ(k) para cada k fixo**. Em particular, não se pode omitir permanentemente nenhum índice livre de quadrados. A recíproca não segue: convergência dos coeficientes um a um não controla a energia da cauda.

## Consequência para o ataque

A cota superior finita e a obstrução esparsa vêm da representação concreta, sem supor RH. A construção de ganho dos blocos SU219 continua utilizável se cada bloco contiver todos os geradores necessários. O que não ficou provado é um teto uniforme para D_N log(N+2), ou para as somas de déficits de SU220, no espaço completo.
