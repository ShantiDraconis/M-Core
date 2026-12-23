# Riemann — obstrução conjunta de momentos e log-concavidade
Data: 2026-12-22. Resultado matemático demonstrado em texto; verificação aritmética exata em Python; Lean não executado. Não é prova ou refutação de RH.

## Alvo no checkpoint

Em `d52388ac74b7f95c50bd94053ce99e997b3f1bd1`, `atk-kernel/ATK/XiMomentos.lean` representa os coeficientes de Xi por momentos positivos divididos por `(2n)!`; `atk-kernel/ATK/XiTP.lean` liga a não negatividade total dos menores de Toeplitz a RH. O contraexemplo já existente de log-concavidade não impõe a representação por momentos positivos. A questão aqui é se acrescentar a representação por momentos e Hankel semidefinida basta.

## Contraexemplo exato

Considere a medida positiva finita μ = 4 δ₀ + δ₁ em [0,∞). Seja m_n = ∫ u^(2n) dμ(u), tomando u^0 = 1, e a_n = m_n/(2n)!.

Então m_0=5 e m_n=1 para n≥1. Assim a_0=5, a_1=1/2, a_2=1/24, a_3=1/720; todos os coeficientes são estritamente positivos.

1. Hankel semidefinida positiva em qualquer ordem e deslocamento: para s≥0 e qualquer vetor real finito v, a forma quadrática Σ_ij v_i v_j m_(s+i+j) é ∫ u^(2s)(Σ_i v_i u^(2i))² dμ≥0. Os momentos também são log-convexos.
2. Log-concavidade estrita em todos os índices: a_1²=1/4>5/24=a_0a_2. Para n≥1, a_(n+1)²/(a_n a_(n+2)) = (2n+4)(2n+3)/((2n+2)(2n+1))>1.
3. Menor de Toeplitz negativo: escolha linhas 1,2,3 e colunas 0,1,2, com entradas a_(i−j) para i≥j e zero caso contrário. O determinante é a_1³ − 2 a_0 a_1 a_2 + a_0² a_3 = 1/8 − 5/24 + 25/720 = −7/144 < 0.

Há também um zero explicitamente não real da função inteira B(z)=Σ a_n z^n. A série tem raio infinito e B(w²)=4+cosh(w) para todo w complexo. Seja t=log(4+√15)>0. Como cosh(t+iπ)=−4, tem-se B((t+iπ)²)=0 e Im((t+iπ)²)=2πt>0.

Portanto, uma representação por momentos positivos, positividade de Hankel, positividade dos coeficientes, log-concavidade estrita e inteireza, mesmo juntas, não garantem a não negatividade total de Toeplitz nem zeros reais da série correspondente.

## Reprodutibilidade

O cálculo seguinte foi executado com frações racionais exatas; determinante −7/144 e as primeiras 100 desigualdades estritas confirmados. A demonstração universal é a identidade de fatoriais acima, não a enumeração finita.

```python
from fractions import Fraction as F
from math import factorial
a = lambda n: F(5) if n == 0 else F(1, factorial(2*n))
D = a(1)**3 - 2*a(0)*a(1)*a(2) + a(0)**2*a(3)
assert D == F(-7, 144)
assert all(a(n+1)**2 > a(n)*a(n+2) for n in range(100))
```

## Fronteira residual

A medida deste contraexemplo é atômica, não é o núcleo genuíno Φ. O resultado elimina uma inferência genérica baseada apenas nas propriedades listadas; não elimina uma rota que utilize propriedades adicionais do núcleo de Xi. Em particular, continua aberta a produção de não negatividade total para a sequência aXi, ou de um contraexemplo genuíno para ela.

Proveniência: [XiMomentos](https://github.com/ShantiDraconis/M-Core/blob/d52388ac74b7f95c50bd94053ce99e997b3f1bd1/atk-kernel/ATK/XiMomentos.lean), [XiTP](https://github.com/ShantiDraconis/M-Core/blob/d52388ac74b7f95c50bd94053ce99e997b3f1bd1/atk-kernel/ATK/XiTP.lean), [TruncamentoToeplitz](https://github.com/ShantiDraconis/M-Core/blob/d52388ac74b7f95c50bd94053ce99e997b3f1bd1/atk-kernel/ATK/TruncamentoToeplitz.lean). Não foi estabelecida prioridade bibliográfica para esta observação. Nenhuma testemunha terminal certificada; não altera FINAL_ROOT_MATH.
