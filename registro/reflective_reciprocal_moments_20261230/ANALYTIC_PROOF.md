# Critério residual de momentos recíprocos (ShantiDraconis)
Autor do enquadramento paramétrico: Tiago FAGLIARI. Derivação desta rodada 2026-12-30.
A formulação não reivindica originalidade dos teoremas clássicos utilizados.

## Separação exata de domínio e parâmetros
Para h real e s=A/B+it, B≠0, v=(s-h/2)^2, v=(A/B-h/2)^2-t²+2it(A/B-h/2). O transporte h=1 é feito somente após recuperar a equação funcional da xi original. O eixo não é imposto como condição de zero.

Se H(u)=xi(1/2+u), então H é inteira par de ordem 1. A expansão H(u)=Σ a_n u^(2n) define a única K inteira K(v)=Σ a_n v^n. Como M_K(r)=M_H(√r), K tem ordem 1/2. K(0)≠0: η(1/2)>0 pela série alternada, ζ(1/2)=η(1/2)/(1−√2)≠0, e os demais fatores não se anulam no centro. A transformação preserva multiplicidades para u≠0, pois sua derivada 2u não se anula; no centro uma raiz de K teria multiplicidade dobrada em H, mas K(0)≠0.

## Coeficientes sem valores impostos
Escreva K'/K=Σ_{n≥0} c_n v^n na vizinhança de 0.
Pelo produto de séries,
a_0 c_n=(n+1)a_(n+1)−Σ_{j=0}^{n-1}a_(n-j)c_j.
Logo p_(n+1)=(-1)^n c_n é determinado por esta recorrência, sem novas incógnitas independentes. Os três primeiros:
p1=a1/a0;
p2=(a1²−2a0 a2)/a0²;
p3=(a1³−3a0 a1 a2+3a0² a3)/a0³.
Se os zeros v_j de K são contados com multiplicidades, o produto de Hadamard de gênero zero, permitido pela ordem 1/2, dá K(v)=K(0)∏_j(1−v/v_j), com Σ 1/|v_j|<∞. Portanto p_m=Σ_j x_j^m onde x_j=−1/v_j. A soma absoluta e o controle local da cauda legitimam a expansão de K'/K; coeficientes p_m permanecem reais por conjugação.

## Critério equivalente, sem pressupor a localização
Fixe r>0 tal que K não se anule em |v|<r (existe por K(0)≠0), e R=1/r. Isso não pressupõe a hipótese de Riemann. Para todos n,k≥0, defina
D_{n,k}=Σ_{j=0}^k(-1)^j binom(k,j) p_(n+j+1)/R^(n+j).
Então todos os zeros de K são reais negativos se, e somente se, D_{n,k}≥0 para todos n,k.

Necessidade: se todos v_j<0, então 0<x_j≤R. Temos
D_{n,k}=Σ_j x_j (x_j/R)^n (1−x_j/R)^k≥0,
com convergência absoluta, inclusive quando algum x_j=R.

Suficiência: as desigualdades são exatamente a monotonicidade completa de m_n=p_(n+1)/R^n. Pelo teorema clássico de Hausdorff, existe medida positiva finita μ em [0,1] com m_n=∫z^n dμ(z). Sua transformada
F(v)=∫ [1/(1+Rvz)] dμ(z)
é holomorfa em C\(-∞,−1/R]; integração e derivação localmente dominadas no compacto [0,1]. Em |v|<1/R, a série geométrica e convergência dominada dão F(v)=Σ (-1)^n R^n m_n v^n=K'(v)/K(v). Pelo teorema da identidade para funções meromorfas no domínio conexo C\(-∞,−1/R], F coincide com K'/K. Cada zero de K teria polo de K'/K, com resíduo igual à multiplicidade positiva. F não tem polos nesse domínio; logo nenhum zero está nele. Todo zero de K está no semieixo real negativo. Pelo transporte quadrático, isso implica RH.

A obrigação residual explícita é provar todos D_{n,k}≥0 para os coeficientes da xi genuína ou verificar rigorosamente um D_{n,k}<0. Não foi deduzida a positividade universal. O teorema analítico acima é uma prova matemática com teoremas clássicos (Hadamard, Hausdorff e identidade), NÃO um termo Lean desses fundamentos.

## Refutação da inferência finita
Para h livre, d=1 e t=3, G(u)=[(u−1)^2+9][(u+1)^2+9]=u⁴+16u²+100. K(v)=v²+16v+100, raízes −8±6i. O primeiro teste a1²−2 a0 a2=56>0, embora os zeros sejam não reais.
Os recíprocos orientados x=−1/v são (4±3i)/50;
p1=4/25, p2=7/1250, p3=−11/15625.
Para um par genérico a±ib, p1=2a, p2=2(a²−b²), p3=2(a³−3ab²), e
p1 p3−p2²=−4 b²(a²+b²)<0 quando b≠0.
A violação é do modelo próprio, não uma refutação da xi.
Em uma soma infinita, outros zeros podem compensar a contribuição do par; não se infere essa desigualdade estrita para a xi a partir de um par isolado.

## Fontes clássicas
Griffin, Ono, Rolen, Thorner, Tripp e Wagner, Jensen polynomials for the Riemann xi-function, Advances in Mathematics (2022), https://arxiv.org/abs/1910.01227. Critério clássico por hiperbolicidade de Jensen; distinto da implementação de momentos desta rodada.
O'Sullivan, Zeros of Jensen polynomials and asymptotics for the Riemann xi function, https://fsw01.bcc.cuny.edu/cormac.osullivan/Research/xi-revised.pdf. Ordem um da xi e representação de derivadas.
Hausdorff: teorema clássico de representação de sequências de momentos em [0,1]. A condição de monotonicidade completa é empregada integralmente, não testada apenas em ordem finita.

Liu e Pego, On generating functions of Hausdorff moment sequences, Transactions of the AMS (2016), https://sites.math.duke.edu/~jliu/pdf/Liu_Pego_TAMS_2016.pdf. Caracterização pela monotonicidade completa e função geradora; utilizada aqui como fundamento clássico.
