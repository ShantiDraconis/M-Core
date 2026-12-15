# A37–A42 — primeira execução matemática exata

O módulo frontier_exact.py contém operações determinísticas executadas localmente
em Python. frontier_agents.py conecta os resultados à base agentes42.py. O
núcleo exato foi testado; o runner integrado e o kernel Lean não foram executados.
Não há fatos terminais admitidos no motor de síntese. Os rótulos das regras são
um registro de implicações, não uma verificação de seus tipos pelo kernel.

## A37: comparar o manifesto terminal com o extrator histórico
O produtor de Beal mudou de GCDLowerBoundSmallExponents para ExclusaoResidualFinal.
O módulo BealProducerComparison.lean expressa a implicação direta e a recíproca
sob B8, sem precisar de B2 na comparação. RH usa DN→0 em vez da majorante forte.
A lista de hipóteses antiga é apenas extração sintática.

## A38: síntese de implicações
Encadeamento direto de regras com todas as premissas obrigatórias. Sem fatos
iniciais, nenhuma conclusão terminal. A demonstração de funcionamento usa fatos
hipotéticos, não provados. O ciclo P→Q, Q∧B8→P não cria evidência do nada.

## A39: invariante exato
Para t>1, rho_k(t)=1/(kt). S=sum c_k/k. O resíduo é -S/t e a integral
quadrática em (1,∞) é S². Extensão dos coeficientes com zeros preserva S e S².
Isto é uma identidade do produtor concreto, não um invariante comum a todas
as conjecturas.

## A40: contração
Para x_(n+1)=L+q(x_n-L), 0≤L≤x_0, 0≤q<1, por indução
x_n=L+q^n(x_0-L). O limite é L, não necessariamente zero.
252 verificações racionais de 3 pisos, 4 fatores e 21 índices. Não se demonstrou
que DN obedece a essa recorrência.

## A42: testemunhas racionais para RH e A41: transferência
Seja S=sum c_k/k. Para j≥1, no intervalo aberto (1/(j+1),1/j),
floor(1/(kt))=floor(j/k), salvo extremos de medida zero. O resíduo é
A_j-S/t com A_j=1+sum c_k floor(j/k). O quadrado é convexo em 1/t,
portanto é limitado pelo máximo dos quadrados nas duas extremidades.
O comprimento do intervalo é 1/(j(j+1)).
No intervalo (0,1/(J+1)), |R|≤1+sum |c_k|.
Em (1,∞) a integral vale S². Somando:
U(c,J)=S²+(1+sum|c_k|)²/(J+1)
 + sum_{j=1}^J max((A_j-Sj)²,(A_j-S(j+1))²)/(j(j+1)).
Logo DN≤residualSq≤U. O cálculo usa Fraction, e o float só para apresentação.
Para N=5, U<1/3; para N=6, U<8/25. Por monotonicidade, a última
estimativa vale para todo M≥6. São limites finitos, não um majorante
tendendo a zero. A prova analítica da desigualdade U ainda não foi
formalizada em Lean.

## Executar
```sh
cd atk-kernel
python3 -I mcnf/frontier_exact.py
python3 -I mcnf/agentes42.py
```
A execução do segundo comando usa também os agentes anteriores e seus
artefatos. Nenhum portão, status terminal, auditor ou FINAL_ROOT foi alterado.
