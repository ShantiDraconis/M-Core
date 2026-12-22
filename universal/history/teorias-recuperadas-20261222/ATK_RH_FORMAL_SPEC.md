# ATK–RH: especificação algébrica e analítica auditável

## Escopo e estado
**PROVEN:** identidades de seis pontos, K6, operadores de reflexão, transporte de zeros e estimativas de truncamento. **PROPOSED:** operadores e energias aqui definidos como organização do problema; não se reivindica novidade bibliográfica. **OPEN_MATH:** demonstrar que todo zero de xi tem parte real 1/2. **LEAN_KERNEL:** NOT_EXECUTED.

## 1. Universo e axiomas
Corpo de escalares R, extensão C, operações de corpo usuais; divisão somente por elementos não nulos. Função xi inteira, xi(s)=xi(1-s), xi(conj(s))=conj(xi(s)). Para rho zero, d=Re(rho)-1/2 e t=Im(rho).

## 2. Vetores e operadores
x=d(1,-1,-1,1,0,0), y=t(1,1,-1,-1,1,-1). Ambos somam zero, são ortogonais, ||x||²=4d², ||y||²=6t². Reflexões R(d,t)=(-d,t), C(d,t)=(d,-t); R²=C²=I, RC=CR. Projetores Px(d,t)=(d,0), Py(d,t)=(0,t), Px²=Px, Py²=Py, PxPy=0, Px+Py=I.

## 3. Grafo K6
L=6I-J, J=11ᵀ. Lx=6x, Ly=6y. Spec(L)={0,6 (multiplicidade 5)}. Energia E(z)=Σ_{i<j}|zi-zj|² = z*Lz=24d²+36t². Energia horizontal Ex=xᵀLx=24d². Para um zero rho: Ex=0 sse Re(rho)=1/2. A simetria por si só NÃO obriga Ex=0.

## 4. 3D, 4D, 5D
Se X_i^(D)=(x_i,y_i,w_{3i},...,w_{Di}), então E_D=24d²+36t²+Σ_{k=3}^D w_kᵀ L w_k. E_D>=24d²+36t². As coordenadas extras são livres; não são restrições sobre xi. Rotações ortogonais preservam a energia.

## 5. Pentagramas e círculos
Para orientação alpha, pentagrama de vértices p_k=R exp(i(alpha+2πk/5)), com arestas k->k+2 mod 5. Rotação por 72° apenas permuta os vértices: cinco orientações 0°,45°,90°,135°,180° não são cinco restrições analíticas independentes. Círculos concêntricos: |z|=r. Quadrados: q_k=r exp(i(beta+kπ/2)), beta=0 ou π/4. Hexagrama regular: seis vértices exp(i(θ+kπ/3)); K6 tem 15 arestas, 20 triângulos e 15 quadriláteros; exatamente três retângulos inscritos e nenhum quadrado com apenas os seis vértices originais.

## 6. Zeros, produtos, quocientes
Se F holomorfa e F(a)=0 de ordem m, F=(z-a)^m u com u(a) !=0. Multiplicação por fator holomorfo não nulo preserva zeros e ordens. Quociente F/G com ordens m,n em a tem ordem m-n como função meromorfa após continuação: positiva zero, nula valor não zero, negativa polo. 0/0 não é valor numérico. A transformação de variável z->az+b, a!=0, preserva ordem de zeros, mas não necessariamente a linha crítica sem transportar a linha de referência.

## 7. Erro de truncamento
eta(s)=Σ_{k>=1}(-1)^{k-1}k^{-s}, Re(s)>0; P_M(s)=Σ_{k=1}^{2M}(-1)^{k-1}k^{-s}. Pelo emparelhamento da cauda e integral: |eta(s)-P_M(s)| <= |s|/Re(s) * (2M)^(-Re(s)). Se |P_M(s)| > E_M(s), eta(s) !=0. Caso contrário, resultado inconclusivo. Para K_n={1/2+1/n <= Re(s) <= 1-1/n, |Im(s)|<=n}, n>=5, RH sse todo K_n não contém zeros de eta, sse ∀n ∃M min_{K_n}|P_M|>E_{n,M}. A última condição ainda não foi provada universalmente.

## 8. Fluxos
u(s)=|eta(s)|², ∂σu=2 Re(eta' conj(eta)), ∂tu=-2 Im(eta' conj(eta)); Δu=4|eta'|²>=0. Em regiões sem zeros, campo logarítmico eta'/eta, cuja integral sobre contorno conta zeros. Sub-harmonicidade não exclui zeros (exemplo F(z)=z).

## 9. Lacuna terminal
A implicação xi(1/2+d+it)=0 => d=0 é RH. Ex=24d² é identidade, não produtor de sua anulação. Um operador autoadjunto H que realizasse todo zero rho como autovalor (rho-1/2)/i implicaria RH, mas a existência dessa correspondência não foi demonstrada. Nenhuma originalidade científica foi estabelecida por busca exaustiva da literatura.

## 10. Verificação exata
O script verify.py computa simbolicamente coeficientes da energia e testa os operadores e casos dimensionais. Uma verificação finita não certifica RH.
