# W09_LRQ · Reconstrução quântica: a condição de continuidade
**Alvo.** [LRQ](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/Conditional/YangMills.lean) pede transporte dos axiomas OS à teoria quântica e da taxa de clustering à lacuna do mesmo objeto reconstruído. [OSTransferencia](https://github.com/ShantiDraconis/M-Core/blob/931db9589ed9acd5d392684bfd0fa616b16f3639/atk-kernel/ATK/OSTransferencia.lean) contém o mecanismo abstrato de transferência.

**Teste em texto.** Em \(\mathbb C^2\) com vácuo \(\Omega=(1,0)\), defina \(P(0)=I\) e \(P(t)=\Pi_\Omega\) para \(t>0\). É um semigrupo de contrações simétricas que preserva o vácuo. Correlações centradas somem para todo \(t>0\), mas \(P(t)\) não converge fortemente a \(I\) em zero. Assim o mero decaimento centrado não fornece um gerador \(H\) com \(P(t)=e^{-tH}\).

**Reparo preciso.** Exigir para os observáveis densos \(v\) que \(\Re\langle v,P(t)v\rangle\to\|v\|^2\) quando \(t\downarrow0\). Então \(\|P(t)v-v\|^2\le2(\|v\|^2-\Re\langle v,P(t)v\rangle)\to0\). Aproximação densa e a contractividade estendem a convergência a todo o espaço. Para o semigrupo simétrico fortemente contínuo, a teoria espectral fornece o gerador autoadjunto não negativo. Isso valida este passo funcional, não a teoria física inteira. [Osterwalder–Schrader, artigo original](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-31/issue-2/Axioms-for-Euclidean-Greens-functions/cmp/1103858969.pdf).

**Próximo termo faltante.** Construir os dados OS e verificar a continuidade, as simetrias e observáveis pertinentes e a fidelidade para o modelo quântico 4D.

## Demonstração individual verificada no Lean

O kernel verificou a passagem da convergência diagonal à convergência forte por vetor e sua extensão de observáveis densos a todo o espaço de Hilbert, para contrações não expansivas. O termo formal não recebe um Hamiltoniano pronto, mas ainda recebe o limite diagonal e não reconstrói a teoria 4D.

[Fonte Lean](source/W09_OSDiagonalContinuity.lean) · [Relatório de axiomas](source/W09_OSDiagonalContinuity.log).
