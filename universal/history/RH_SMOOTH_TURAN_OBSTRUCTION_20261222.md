# RH — um núcleo suave com desigualdades de Turán e zeros não reais

Data: 2026-12-22. Demonstração matemática textual e conferência de aritmética exata. Lean não executado. Não é uma refutação da hipótese de Riemann nem uma alegação de anterioridade bibliográfica.

## Alvo concreto

No checkpoint d52388ac74b7f95c50bd94053ce99e997b3f1bd1, `ATK.TuranDisp.turan_disp` liga a monotonia de ψ(u)=−K′(u)/(uK(u)) às desigualdades de dispersão de ordem 2. A rota de `XiTP` exige não negatividade total, não apenas ordem 2. A investigação anterior com uma medida atômica não contemplava as hipóteses suaves. A seguir eliminamos também a inferência genérica que acrescenta regularidade, monotonia estrita de ψ e crescimento de ordem inferior a um.

## Construção

Sejam ε=exp(−30), p(x)=1+x/4+x²/32 e
Kε(u)=exp(−u²−εu⁴)p(u²), u≥0.

Defina m_n=∫₀^∞ Kε(u)u^(2n)du e Bε(z)=Σ_{n≥0} m_n z^n/(2n)!.
Equivalentemente, Bε(z)=∫₀^∞ Kε(u) cosh(u√z)du, onde a expressão de cosh é interpretada pela série par, independente da escolha da raiz.

1. Kε é estritamente positivo, suave, com todos os momentos de Kε e Kε′ integráveis e decaimento rápido.
2. ψε(u)=2+4εu²−2p′(u²)/p(u²). Para x≥0, p″p−(p′)²=−x/64−x²/512 ≤0. Logo ψε′(u)=8εu−4u(log p)″(u²)>0 para u>0.
3. A identidade de dispersão de ordem 2, aplicada a esse núcleo, dá (2n+3)m_(n+1)²≥(2n+1)m_n m_(n+2). Multiplicando pelos fatores fatoriais positivos, γ_n=n! m_n/(2n)! satisfaz γ_(n+1)²≥γ_nγ_(n+2). Em particular os coeficientes positivos de Bε são log-côncavos; a desigualdade de ordem 2 vale.
4. Para r=|z|, |cosh(u√z)|≤exp(u√r). Maximizar u√r−εu⁴ em u≥0 dá 3r^(2/3)/(4^(4/3)ε^(1/3)). Portanto |Bε(z)|≤C exp(Cε r^(2/3)), com C=∫₀^∞exp(−u²)p(u²)du finito. A série define função inteira, por convergência uniforme em compactos, de ordem no máximo 2/3 (<1).

## Zero não real: localização rigorosa

No caso ε=0, pela integral gaussiana e diferenciação em w de ∫₀^∞ e^(−u²)cosh(uw)du=(√π/2)e^(w²/4),
B₀(z)=(√π/2)e^(z/4)(z²+44z+588)/512.

Cálculo: os fatores de u² e u⁴ correspondem respectivamente a 1/2+z/4 e 3/4+3z/4+z²/16. O discriminante do polinômio é −416. Os zeros simples são z±=−22±2i√26.

Tome o círculo |z−z+|=1. Temos |z|≤√588+1<26 e Re(z)≥−23. Assim:
|B₀(z)|≥(√π/2)e^(−23/4)(4√26−1)/512.

Por 0≤1−e^(−εu⁴)≤εu⁴ e u√|z|≤u²/2+13:
|Bε(z)−B₀(z)|≤εe^13∫₀^∞e^(−u²/2)u⁴ p(u²)du
= εe^13 √(π/2) (3+15/4+105/32)
= εe^13 √(π/2) 321/32.

Dividindo pela cota inferior de |B₀|, a razão é no máximo
εe^(75/4) √2 (321·16)/(4√26−1).
Com ε=e^(−30), √2<2, 4√26−1>19 e e>2, esta razão é menor que 10272/(19·2^11)<1.

Pelo teorema de Rouché, Bε tem exatamente um zero dentro de |z−z+|<1, que está inteiramente no semiplano superior. Logo Bε não tem apenas zeros reais negativos.

## Consequência precisa

Este é um exemplo de núcleo positivo, analítico, rapidamente decrescente, com ψ estritamente crescente, momentos positivos, desigualdades de Turán e função inteira de ordem <1, cuja respectiva série de momentos tem um zero não real. A combinação genérica dessas propriedades não implica não negatividade total de Toeplitz.

A demonstração não diz que o núcleo genuíno Φ de Riemann seja substituível por Kε. Ela mostra que a próxima estimativa deve empregar uma propriedade adicional específica de Φ (por exemplo, uma desigualdade para uma família de menores de ordem maior), ou uma rota independente. Não conclui a conjectura.

## Evidência e dependências

Aritmética inteira conferida: coeficientes [588,44,1], discriminante −416, módulo quadrado do zero 588, e 10272 < 38912. Demonstração usa integral gaussiana, diferenciação dominada, desigualdade de Young, identidade de dispersão por integração por partes e Rouché. Nenhum axioma extra é postulado; não houve auditoria Lean desta nota.

Fontes do projeto: [TuranDispersao.lean](https://github.com/ShantiDraconis/M-Core/blob/d52388ac74b7f95c50bd94053ce99e997b3f1bd1/atk-kernel/ATK/TuranDispersao.lean), [XiTP.lean](https://github.com/ShantiDraconis/M-Core/blob/d52388ac74b7f95c50bd94053ce99e997b3f1bd1/atk-kernel/ATK/XiTP.lean). [Contraexemplo atômico anterior](https://github.com/ShantiDraconis/M-Core/blob/233ef10d6c486766a61774da8cd7df7f3759b955/universal/history/RH_MOMENT_LOGCONCAVITY_OBSTRUCTION_20261222.md).
