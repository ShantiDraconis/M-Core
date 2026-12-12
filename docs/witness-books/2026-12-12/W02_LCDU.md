# W02_LCDU · Navier–Stokes: do estiramento positivo à cota
**Base.** O [tipo exato de LCDU](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/Conditional/NavierStokes.lean) exige uma cota de enstrofia finita em \([0,T)\) para todo dado admissível e horizonte suave. O [critério B3](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/ObligationsClosed.lean) já foi verificado e será reutilizado.

**Estimativa em texto.** Para uma solução suave não forçada em que a identidade de enstrofia é válida, ponha \(E=\|\omega\|_2^2\), \(S=(\nabla u+\nabla u^\top)/2\) e \(s_+(t)=\operatorname{ess\,sup}_x\max(0,\lambda_{\max}(S(x,t)))\). O termo de transporte cancela por \(\operatorname{div}u=0\). A parte antissimétrica de \(\nabla u\) não contribui para a forma quadrática. Logo
\[
\tfrac12E'+\nu\|\nabla\omega\|_2^2=\int\omega^\top S\omega\le s_+ E,\qquad
E(t)\le E(0)\exp(2\int_0^t s_+(s)\,ds).
\]
A segunda desigualdade segue multiplicando a primeira, após descartar a dissipação, pelo fator integrante. Na ligação do projeto a enstrofia é \(\|\nabla u\|_2^2\), igual a \(\|\omega\|_2^2\) para campos \(H^1\) incompressíveis nas condições usuais de integração por partes.

**Próximo termo faltante.** Provar o controle de \(\int_0^T s_+\) de forma que não dependa da regularidade no instante \(T\), ou produzir outra estimativa que dê diretamente o B requerido. Suavidade em \([0,T)\) não garante a integral até \(T\). Sem verificação Lean desta rota nesta rodada.

## Demonstração individual verificada no Lean

O kernel verificou `of_enstrophy_balance`: da desigualdade escalar de balanço e de uma primitiva diferenciável \(A\) de \(2s\), com \(A(0)=0\) e \(A(t)\le K\) no semiaberto, a prova constrói \(B=E(0)e^K\). O fator \(E(t)e^{-A(t)}\) tem derivada não positiva. A hipótese que falta para O3 é o controle de \(A\) para as soluções reais até \(T\), não a construção de \(B\) a partir dele.

[Fonte Lean](source/W02_FatorIntegrante.lean) · [Relatório de axiomas](source/W02_FatorIntegrante.log).
