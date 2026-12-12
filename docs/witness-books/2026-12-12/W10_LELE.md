# W10_LELE · Yang–Mills: lacuna uniforme em unidades físicas
**Alvo.** [LELE](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/Conditional/YangMills.lean) pede, para cada grupo compacto simples, dados euclidianos adequados com uma taxa positiva. [Registro V14](https://github.com/ShantiDraconis/M-Core/commit/2d7481de3c1612ec5c7688b87f81293c3faa8031) tem escopos históricos condicionais; não é prova da teoria contínua. [Enunciado de Jaffe–Witten](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf).

A [assinatura V14 na sua revisão histórica](https://github.com/ShantiDraconis/m-core-yang-mills/blob/a916f6ce03b305f61040fd3dd08e6c6cd98c84f6/lean/MCore/YangMills/A1/ReducedMaterialCoreV14.lean) recebe o núcleo material como argumento; contém nesse argumento a construção contínua, clustering uniforme e controle do limite. A palavra FINAL_ROOT no codomínio não prova que o núcleo tem uma testemunha.

**Transporte em texto.** Com escala \(a_n\to0\) e transferência \(T_n\) preservando o vácuo, se a norma no complemento do vácuo satisfaz \(\lambda_n\le e^{-m a_n}\) para um único \(m>0\) do grupo fixado, então para \(k_n=\lfloor t/a_n\rfloor\),
\[
|\langle v_n,T_n^{k_n}v_n\rangle|\le\|v_n\|^2e^{-m a_n k_n}\qquad(v_n\perp\Omega_n).
\]
Se as correlações normalizadas e \(\|v_n\|^2\) convergem para as mesmas quantidades do limite, \(a_n k_n\to t\) dá \( |C_v(t)|\le C_v(0)e^{-mt}\). Não é preciso pressupor um espaço de Hilbert comum para a etapa de passagem por correlações.

**Por que lacunas finitas isoladas não bastam.** Num espaço com vácuo comum, \(H_ne_k=\max(1/n,1/k)e_k\) e \(He_k=e_k/k\) no ortogonal do vácuo, com ambos zero no vácuo. Temos \(\|H_n-H\|\le1/n\) e cada \(H_n\) tem lacuna \(1/n\), mas o limite não tem lacuna positiva.

**Próximo termo faltante.** Demonstrar a cota uniforme em escala física, construir a medida/teoria contínua genuína e provar que as correlações reconstruídas são as mesmas do limite.

## Demonstração individual verificada no Lean

O kernel verificou a passagem da cota uniforme ao limite de correlações escalares, sob hipóteses de convergência. Também verificou que \(g_n=1/(n+1)>0\) para cada corte não admite uma cota inferior positiva independente de \(n\). A lacuna em unidades físicas e o limite da teoria real continuam por construir.

[Fonte Lean](source/W10_Uniformity.lean) · [Relatório de axiomas](source/W10_Uniformity.log).
