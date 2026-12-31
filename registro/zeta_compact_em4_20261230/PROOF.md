# Exclusão compacta da função zeta genuína (ShantiDraconis)
2026-12-30. A, B e t permanecem livres até o domínio explícito; sigma=A/B, B≠0.
O cálculo usa a zeta clássica, não uma função polinomial alternativa.

## Resultado matemático com aritmética intervalar reexecutável
Para 9/16 ≤ sigma ≤ 15/16 e 14 ≤ t ≤ 15:
  |zeta(sigma+it)| ≥ 10016574640357341455929492791 / 10^30 > 1/100.
Este é um limite inferior racional comprovado pelo cálculo intervalar, não
o valor exato do mínimo. O compacto contém infinitos pontos; não é uma
checagem de 2432 pontos isolados. Por conjugação, a mesma cota vale para
-15≤t≤-14. Por equação funcional (fatores não nulos na faixa aberta), também
não há zeros nos compactos refletidos 1/16≤sigma≤7/16, 14≤|t|≤15; a cota
numérica de módulo não é transportada sem estimar os fatores.

## Fórmula exata
N=32, s=sigma+it. Defina
P(s)=sum_{n=1}^{31} n^(-s) + 32^(1-s)/(s-1) + 32^(-s)/2
     + s*32^(-s-1)/12 - s(s+1)(s+2)*32^(-s-3)/720.
Euler–Maclaurin com quarto termo fornece ζ(s)=P(s)−R(s), onde
R(s) = s(s+1)(s+2)(s+3)/24 *
       integral_32^infinity B4({x}) x^(-s-4) dx.
Segue primeiro para Re(s)>1 por soma finita e limite, e por continuação
analítica na região Re(s)>0, s≠1. A identidade também é obtida de DLMF
2.10.1 com m=2 ao integrar o termo constante B4 junto do termo de borda;
B2=1/6 e B4=-1/30. A complexidade é preservada, aplicando a fórmula a
componentes reais/imaginárias. Fonte: https://dlmf.nist.gov/2.10.E1 e
https://dlmf.nist.gov/25.2.

Como B4(u)=u²(1−u)²−1/30, 0≤u≤1, tem |B4(u)|≤1/30
(pois u(1−u)≤1/4). Portanto
|R(s)| ≤ |s(s+1)(s+2)(s+3)| 32^(-sigma-3)/(720(sigma+3)).
Em 1/2≤sigma≤1, |t|≤15 temos |s+j|≤16+j e 32^(-sigma)≤1/4.
Logo a cota uniforme exata é
E=16*17*18*19/(720*3*4*32³)=323/983040.
Este limite do resíduo integral genuíno foi formalizado sob essas hipóteses
em Lean (rem4_uniform), sem depender da conjectura.
A igualdade de ζ com P−R via Euler–Maclaurin foi demonstrada acima no
quadro clássico; ainda é uma hipótese explícita no transporte Lean
em4_error_of_identity (não um axioma, não um fechamento de kernel).

## Intervalos de inteiros
Q=10^30. Todo intervalo é o par de inteiros [l,u] representando [l/Q,u/Q].
Adição e simetria são exatas. A multiplicação usa mínimo e máximo dos quatro
produtos, com piso/teto após divisão por Q; a inversão usa extremos invertidos
com piso/teto e exige 0 fora do intervalo. Quadrado inclui o ponto 0 quando
o intervalo o contém. As operações complexas usam pares de intervalos.
Nenhuma chamada numérica de zeta ou floats é usada para a prova.

Para n=2^k y, 1≤y<2, log n=k log 2+log y. Com u=(y−1)/(y+1)∈[0,1/3]:
log y=2∑_{j=0}^{31}u^(2j+1)/(2j+1)+r,
0≤r≤2u^65/(65(1−u²)).
Os extremos são Fractions exatas antes do arredondamento inclusivo ao Q.

Para exp(z) divide-se z por 2 sucessivamente até que a norma L1 de toda
a caixa seja ≤1; a série até grau 20 tem erro em módulo ≤3/21!, pois e<3.
Repetidas quadraturas recuperam exatamente a escala original por inclusão
de intervalos. O módulo de n^(-s) é monótono na parte real; a fase em t
varia por no máximo log(n)|t−t0| (desigualdade arco-corda).
Esses intervalos são combinados para calcular P sobre toda caixa fechada;
E é adicionado a ambas as componentes, preservando real e imaginária.

Cada folha do certificado contém extremos da caixa, quatro extremos
inteiros da imagem e margem inferior max(0,l_re,-u_re,l_im,-u_im)/Q.
A subdivisão recursiva em metades preserva a união fechada e um verificador
independente de partições por fatias confirma a cobertura sem lacunas.
Em cada caixa, se uma coordenada tem módulo ≥δ, então |ζ|≥δ.
A segunda avaliação de todas as folhas confere novamente os extremos;
portanto o menor limite inferior é válido uniformemente no compacto inteiro.

## Limites de certificação
O programa de intervalos exatos e a prova clássica de sua inclusão são uma
certificação computacional independente. Lean verifica a cota integral e
o transporte das coordenadas; a implementação inteira de exp/log e a
igualdade analítica EM4 não foram internalizadas em Lean.
O mínimo exato continua indeterminado; nenhum contraexemplo à RH é obtido.
Não alterar o registro mestre oficial nem contar uma folha terminal.

Complemento: as 2432 margens armazenadas foram também verificadas pelo
kernel Lean, em 38 blocos de 64 usando decide (não native_decide) em
ZetaCompactMargins. A verificação é dos extremos fornecidos pelo avaliador,
não uma prova formal da implementação transcendental. A identidade entre
os extremos e as linhas do JSON é conferida pelo gerador abaixo.
