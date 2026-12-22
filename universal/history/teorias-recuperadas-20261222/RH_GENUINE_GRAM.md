# ATK — Gram genuína Nyman–Beurling

Para q inteiro >= 2, f_q(x)={1/(qx)}-(1/q){1/x}. Em x em (1/(n+1),1/n), f_q=(n mod q)/q.

Com L=mmc(q,s), w_L(r)=[digamma((r+1)/L)-digamma(r/L)]/L, os produtos internos são G(q,s)=soma de r=1 até L-1 de ((r mod q)/q)*((r mod s)/s)*w_L(r). O vetor b(q)=ln(q)/q.

Para q=2,3:
b=(0.34657359027997265471,0.36620409622270323036).
G=[[0.17328679513998632735,0.10630892280265458971],[0.10630892280265458971,0.17695830991757186288]].
D1=1-ln(2)=0.30685281944005469058.
Complemento de Schur s=0.11173933545196986317.
Decremento D1-D2=0.21110503551230066397.
D2=0.09574778392775402661.

Cálculo para geradores genuínos; não demonstra D_N -> 0. Não confundir com matriz-modelo [[2,1],[1,2]].

Estado: ANALYTIC_DERIVATION; OPEN_MATH=true; KERNEL=NOT_RUN.
