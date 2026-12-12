# W01_LEP · Beal: restrição 2-ádica das assinaturas residuais
**Base.** A [descida aritmética](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/BealFermatDescent.lean) reduz o produtor à exclusão das soluções primitivas residuais. A redução não é essa exclusão.

**Lema em texto.** Suponha \(a^x+b^y=c^z\), com bases positivas coprimas duas a duas, \(x,y,z>2\), \(4\mid x,y\) e \(z\) ímpar. Após trocar os termos esquerdos se necessário, \(a\) é par, \(b,c\) são ímpares e
\[
c\equiv1\pmod {2^{\min(x,\,2+v_2(y))}}.
\]
Se \(a,b\) fossem ímpares, cada potência seria \(1\bmod 8\), enquanto \(c\) seria par e \(c^z\) múltiplo de \(8\): contradição. As duas bases não podem ser pares pela coprimalidade. Para \(s=v_2(y)\ge2\), de \(b^2\equiv1\bmod8\) e da fatoração \(A^2-1=(A-1)(A+1)\) segue por quadraturas que \(b^{2^s}\equiv1\bmod 2^{s+2}\). Elevar ao fator ímpar de \(y\) preserva a congruência. Como \(2^x\mid a^x\), temos \(c^z\equiv1\bmod 2^{\min(x,s+2)}\). O fator \(1+c+\cdots+c^{z-1}\) é ímpar; a fatoração de \(c^z-1\) dá o resultado, inclusive para \(c=1\).

**Próximo termo faltante.** Excluir também as soluções na classe sobrevivente e todas as demais assinaturas do residual, ou dar uma descida estrita que as cubra. O lema restringe \(c\) a \(1\bmod16\) ou mais, mas não encerra LEP. Sem verificação Lean deste lema nesta rodada.

## Demonstração individual verificada no Lean

O kernel verificou `coprime_branch_one_mod_sixteen`: se \(a,b\) são coprimos, \(x,y\) são múltiplos positivos de 4 e \(z\ge3\) é ímpar, então \(a^x+b^y=c^z\) implica \(c\equiv1\bmod16\). O código obtém a orientação par/ímpar a partir da própria equação e da coprimalidade: se as duas bases fossem ímpares, a potência direita seria \(2\bmod16\), mas seria também de base par, portanto \(0\bmod8\). As verificações finitas de restos são feitas no kernel, sem oráculo. A versão módulo 16, e não o reforço 2-ádico variável do texto, é a parte formalizada.

[Fonte Lean](source/W01_Residue16.lean) · [Relatório de axiomas](source/W01_Residue16.log).
