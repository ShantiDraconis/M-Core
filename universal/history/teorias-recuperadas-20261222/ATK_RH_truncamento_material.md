# ATK-RH — Certificado material de truncamento

## Definições
Seja rho_k(x)={1/(kx)}, chi=1_(0,1], e E(c)=∫_0^∞(chi(x)-Σ_{k=1}^N c_k rho_k(x))² dx. Então D_infty≤D_N≤E(c).

Escolha racional c_1=-83/100, c_2=19/10. Defina A=c_1+c_2/2=3/25.

## Teorema 1 — mudança de variável
Com t=1/x, dx=-dt/t², obtém-se
E(c)=A²+∫_1^∞ [1-c_1{t}-c_2{t/2}]²/t² dt.
Para m=floor(t), u=t-m∈[0,1),
1-c_1{t}-c_2{t/2} =
  1-(3/25)u, se m par;
  1/20-(3/25)u, se m ímpar.
Em ambos os casos o valor absoluto é ≤1. Logo, para qualquer inteiro T≥1,
0≤E(c)-[A²+∫_1^T(... )²/t²dt]≤1/T.

## Teorema 2 — fórmula finita exata
Para m≥1 defina B_m=1+c_1 m+c_2 floor(m/2). Em [m,m+1), o integrando residual é B_m-A t. Portanto
J_m=∫_m^{m+1}(B_m-A t)²/t² dt
   = B_m²/[m(m+1)]-2 A B_m log((m+1)/m)+A².
Se S_T=A²+Σ_{m=1}^{T-1}J_m, então
S_T≤D_2(c)=E(c)≤S_T+1/T,
e D_infty≤D_2≤E(c)≤S_T+1/T.
A notação D_2(c) acima indica erro do candidato; não é o mínimo D_2.

## Certificado decimal reportado
O valor S_2000≈0.28974600979265127673787784992465523 foi previamente calculado com aritmética de precisão elevada, mas não recebeu certificação intervalar. Com o limite de cauda provado, E(c)≲0.290246009792652. Para uma prova inteiramente certificada, calcular S_T por aritmética intervalar dirigida, usando log com limites racionais.

## Generalização de tolerância
Para obter erro de truncamento ≤ε, basta escolher T≥ceil(1/ε). Por exemplo T=10^6 fornece erro ≤10^-6; T=10^12 fornece erro ≤10^-12, independentemente de executar a soma. A precisão do valor S_T requer certificação numérica separada.

## Fronteira terminal
Nenhuma cota finita sobre E(c) prova D_infty=0. Uma sequência de candidatos c^(N) com E(c^(N))→0, demonstrada uniformemente, implicaria D_infty=0 e RH.

STATUS: TAIL_THEOREM PROVEN (demonstração matemática); FINITE_SUM INTERVAL_CERT PENDING; RH_TERMINAL OPEN_MATH; LEAN_KERNEL NOT_EXECUTED.
