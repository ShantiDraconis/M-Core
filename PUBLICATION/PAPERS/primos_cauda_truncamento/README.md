# Primos, cauda e truncamento: o que a proposta "o mesmo padrão em outro limite" prova

**Estado:** nenhum problema do Milênio é resolvido aqui. A forma literal da proposta é
**refutada**, seis partes são **provadas ou verificadas** pelo kernel do Lean, e a forma
correta da ideia para Riemann é **enunciada e continua aberta**, porque é equivalente à
própria Hipótese de Riemann.

| | |
|---|---|
| Módulo Lean | [`lean/MCore/PrimosCaudaTruncamento.lean`](../../../lean/MCore/PrimosCaudaTruncamento.lean) (Lean 4.19.0, só o núcleo, sem Mathlib) |
| Auditoria | [`audit/kernel/PrimosCaudaTruncamentoAudit.lean`](../../../audit/kernel/PrimosCaudaTruncamentoAudit.lean): fail-closed, todo teorema do namespace com axiomas ⊆ {`propext`, `Quot.sound`, `Classical.choice`} |
| CI | [`.github/workflows/primos-cauda-truncamento.yml`](../../../.github/workflows/primos-cauda-truncamento.yml): kernel, auditoria e dois controles negativos que têm de falhar |
| Companheiro numérico | [`primes_truncation.py`](primes_truncation.py) (numpy/scipy, ~15 s) |

## 0. Resumo

| | Parte da proposta | Declaração Lean | Status |
|---|---|---|---|
| P1 | O padrão visto em todos os limites testados vale em todo limite e nos 8 problemas | `propostaLiteral_falsa` | **Refutada** |
| P2 | Valer "em todos os limites" é o próprio problema | `todos_os_limites_iff` | **Provada** |
| P3 | Nenhuma quantidade finita de limites basta | `nenhum_limite_finito_basta`, `euler41_quebra` | **Provada** |
| P4 | O mesmo padrão transfere a verdade de um problema para outro | `esquema_nao_transfere` | **Refutada** |
| P5 | A simetria $s \mapsto 1-s$ põe os zeros na reta $\mathrm{Re}\,s = \tfrac12$ | `simetria_nao_basta` | **Refutada** |
| P6 | "Riemann = −Riemann": o enunciado fecha ao coincidir com o seu inverso | `sem_autonegacao` | **Refutada** |
| P7 | O ½ local em cada primo: $(p+1-N_p)^2 \le 4p$ (Hasse) | `hasse_32a2`, `hasse_37a1`, `hasse_389a1`, `hasse_5077a1` | **Verificada** para todo primo ímpar $p < 500$, em 4 curvas |
| P8 | Riemann na forma "primos + truncamento + cauda" | `RH_cauda` (definição), `caudaDMR_ate_6` | **Enunciada, aberta**; $n \le 6$ verificados |

Tudo isso está reunido em um único teorema, `teorema_proposto_formalizado`, cuja
conclusão é a conjunção de P1–P8 (com P7 e P8 na forma finita verificada). `RH_cauda`
não aparece nele nem como hipótese nem como conclusão.

## 1. A proposta e o seu enunciado formal

A proposta, nas palavras do autor:

> "É o mesmo padrão, só que em outro limite; por isso os 8 problemas devem ser
> analisados juntos, com base nos primos, na cauda e no truncamento."

Ela retoma duas versões anteriores da mesma ideia: "o problema é o axioma invertido,
Riemann = −Riemann" e "a mesma simetria ½ aparece em todos os problemas".

Para dar um sentido preciso, numeramos os problemas por $k = 0, \dots, 7$ e escrevemos
$Q_k(n)$ para "o problema $k$, truncado no limite $n$, tem o padrão". A forma literal da
proposta é:

$$
\textsf{PropostaLiteral}:\quad \forall\, Q\ \forall N,\ \bigl(\forall n \le N,\ Q_0(n)\bigr) \;\Rightarrow\; \forall k\ \forall n,\ Q_k(n).
$$

Ou seja: se o padrão foi visto em todos os limites até $N$ de um problema, ele vale em
todos os limites de todos os problemas.

## 2. Limites finitos e o infinito (P1–P4)

**P1 (refutada).** O polinômio de Euler $n^2 + n + 41$ é primo para $n = 0, 1, \dots, 39$
e deixa de ser em $n = 40$, porque

$$40^2 + 40 + 41 = 1681 = 41^2.$$

Tome $Q_k(n) :=$ "$n^2+n+41$ é primo" e $N = 39$. A hipótese de
$\textsf{PropostaLiteral}$ vale (são 40 verificações finitas, feitas pelo kernel em
`euler41_ate_39`), e a conclusão falha em $k = 0$, $n = 40$ (`euler41_quebra`). Logo
$\neg\,\textsf{PropostaLiteral}$.

**P2 (provada).** Para qualquer propriedade $Q$ dos naturais,

$$\bigl(\forall N\ \forall n \le N,\ Q(n)\bigr) \iff \forall n,\ Q(n).$$

Da esquerda para a direita, tome $N = n$; da direita para a esquerda é imediato.
Consequência: escrever um problema como "a cauda vale em todo limite $N$" não o reduz a
nada menor. É o mesmo problema, reescrito.

**P3 (provada).** Para todo $N$ existe $Q$ que vale em todo $n \le N$ e não vale para
todo $n$: basta $Q(n) := (n \le N)$, que falha em $N+1$. Nenhuma quantidade finita de
limites verificados prova um enunciado sobre todos os limites. O exemplo de Euler mostra
que isso acontece com padrões aritméticos de verdade, e não só com exemplos artificiais.
A seção 7 traz dois casos célebres em que a quebra só acontece muito longe.

**P4 (refutada).** Sejam $Q_1(n) := 41 \le n^2+n+41$ e $Q_2(n) :=$ "$n^2+n+41$ é primo".
Os dois falam dos mesmos números e coincidem em todo limite $n \le 39$ (ambos
verdadeiros). Mas $Q_1$ vale para todo $n$ e $Q_2$ falha em $n = 40$. Ter o mesmo padrão
nos limites observados não decide a verdade de um problema, e menos ainda a de outro.

## 3. A simetria ½ sozinha não localiza zeros (P5)

A equação funcional de $\zeta$ dá a simetria $s \mapsto 1-s$ em torno de
$\mathrm{Re}\,s = \tfrac12$. A pergunta é se essa simetria, sozinha, obriga os zeros a
ficarem sobre a reta.

Não obriga. No modelo inteiro $t = 10s$, a simetria vira $t \mapsto 10 - t$ e a reta
crítica vira $t = 5$. O polinômio

$$f(t) = (t-3)(t-7)$$

satisfaz $f(10-t) = (7-t)(3-t) = f(t)$ (`fSim_simetrica`) e tem zeros em $t = 3$ e
$t = 7$, isto é, em $s = 0{,}3$ e $s = 0{,}7$, fora da reta (`simetria_nao_basta`).

O exemplo analítico que corresponde a este modelo é a função de Davenport–Heilbronn
(1936). Ela é uma série de Dirichlet com a mesma equação funcional de $\zeta$ e tem zeros
fora da reta crítica; um deles foi calculado nesta pesquisa, perto de
$0{,}8085 + 85{,}6993\,i$. A diferença é que ela não tem produto de Euler. Esse exemplo
analítico não está formalizado aqui.

## 4. "Riemann = −Riemann" (P6)

Para qualquer proposição $P$, $\neg(P \leftrightarrow \neg P)$. Se $P$ valesse, então
$\neg P$ valeria, o que é contradição; logo $\neg P$; mas então $P$ vale, contradição de
novo. Um enunciado não "fecha" ao coincidir com o próprio inverso: essa coincidência é
impossível (`sem_autonegacao`, sem nenhum axioma).

## 5. O ½ local em cada primo: Hasse (P7)

Este é o único lugar da análise em que "o mesmo padrão em todo limite" é, de fato, um
teorema.

Seja $E : y^2 + a_1xy + a_3y = x^3 + a_2x^2 + a_4x + a_6$ e $p$ um primo ímpar. Seja
$N_p$ o número de pontos de $E$ sobre $\mathbb F_p$, contando o ponto no infinito, e
$a_p = p + 1 - N_p$. **Teorema de Hasse (anunciado em 1933, publicado em 1936):** para todo $p$ de boa redução,

$$|a_p| \le 2\sqrt p, \qquad\text{equivalentemente}\qquad a_p^2 \le 4p.$$

É a "Hipótese de Riemann" da curva sobre $\mathbb F_p$: o expoente ½ aparece em cada
primo. Weil provou o análogo para curvas quaisquer (1948) e Deligne, para variedades
(1974).

**O que foi verificado.** O kernel conta $N_p$ e confere $a_p^2 \le 4p$ para todo primo
ímpar $p < 500$ (94 primos) nas curvas 32a2, 37a1, 389a1 e 5077a1, de postos 0, 1, 2 e
3. Nos primos de má redução abaixo de 500 (37 para 37a1, 389 para 389a1) a desigualdade
também vale, porque ali $|a_p| \le 1$. A contagem completa o quadrado,

$$(2y + a_1x + a_3)^2 = 4(x^3 + a_2x^2 + a_4x + a_6) + (a_1x + a_3)^2,$$

e conta as raízes de $v^2 = r$ em $\mathbb F_p$ pelo critério de Euler ($r^{(p-1)/2}$).

**Sanidade.** Os valores calculados para 37a1 são
$a_3, a_5, a_7, a_{11}, a_{13}, a_{17}, a_{19}, a_{23}, a_{29}, a_{31}, a_{37}, a_{41} =
-3, -2, -1, -5, -2, 0, 0, 2, 6, -4, -1, -9$, os coeficientes conhecidos dessa curva.

**Controle negativo.** O limite mais apertado $a_p^2 \le p$ é rejeitado pelo kernel,
porque $a_{41} = -9$ e $81 > 41$. O CI exige essa rejeição.

**O que não foi feito.** O teorema de Hasse para todo $p$ não está formalizado; só as
instâncias. A passagem do ½ local (cada $p$) para o objeto global ($\zeta$, ou
$L(E,s)$) é exatamente o que está em aberto: é a própria Hipótese de Riemann, ou a
conjectura BSD. Os $N_p$ verificados são os fatores do produto truncado
$\prod_{p \le X} N_p/p$ que Birch e Swinnerton-Dyer estudaram (seção 7).

## 6. Riemann na forma "primos + truncamento + cauda" (P8)

**Teorema (Davis, Matiyasevich, Robinson, 1976).** A Hipótese de Riemann é equivalente a

$$
\Bigl(\sum_{k \le \delta(n)} \frac1k - \frac{n^2}{2}\Bigr)^2 < 36\,n^3 \qquad\text{para todo } n = 1, 2, 3, \dots
$$

onde

$$
\delta(x) = \prod_{m < x}\ \prod_{j \le m} \eta(j), \qquad
\eta(j) = \begin{cases} p & \text{se } j = p^k,\ p \text{ primo},\ k \ge 1,\\ 1 & \text{caso contrário.}\end{cases}
$$

Na linguagem da proposta:

* **primos:** $\prod_{j \le m} \eta(j) = \operatorname{mmc}(1, \dots, m) = e^{\psi(m)}$, a
  soma de Chebyshev $\psi(m) = \sum_{p^k \le m} \log p$ truncada em $m$;
* **truncamento:** $\log \delta(n) = \sum_{m<n} \psi(m)$, e a soma harmônica até
  $\delta(n)$ vale $\log\delta(n) + \gamma + o(1)$;
* **cauda:** o desvio em relação a $n^2/2$ tem de ficar abaixo de
  $6\,n^{3/2} = 6\,n \cdot n^{1/2}$. O ½ é o expoente da cauda;
* **todo limite:** a desigualdade tem de valer para todo $n$. Pela P3, nenhum conjunto
  finito de $n$ basta.

**Formalização.** O módulo define $\eta$, $\delta$ e a desigualdade em aritmética
inteira (`caudaDMR`). Com $L = \operatorname{mmc}(1, \dots, \delta(n))$ e
$A = \sum_{k \le \delta(n)} L/k$, tem-se $H_{\delta(n)} = A/L$, e a desigualdade equivale
a $(2A - n^2L)^2 < 144\,n^3L^2$. O enunciado geral é a definição

$$\textsf{RH\_cauda} := \forall n \ge 1,\ \textsf{caudaDMR}(n).$$

Ela fica **só como definição**: nada no módulo a afirma, e a auditoria falha se algum
teorema do namespace tiver `RH_cauda` como conclusão. A equivalência com a Hipótese de
Riemann é o teorema de 1976, citado e **não formalizado**.

**Casos verificados** (`caudaDMR_ate_6`, valor exato; conferidos também por uma
implementação independente em Python com frações):

| $n$ | $\delta(n)$ | $H_{\delta(n)}$ | $(H - n^2/2)^2$ | $36n^3$ |
|---|---|---|---|---|
| 1 | 1 | 1,0000 | 0,25 | 36 |
| 2 | 1 | 1,0000 | 1,00 | 288 |
| 3 | 2 | 1,5000 | 9,00 | 972 |
| 4 | 12 | 3,1032 | 23,98 | 2304 |
| 5 | 144 | 5,5505 | 48,30 | 4500 |
| 6 | 8640 | 9,6414 | 69,87 | 7776 |

Pela P3, esses seis casos não provam nada sobre $\textsf{RH\_cauda}$.

## 7. Companheiro numérico

[`primes_truncation.py`](primes_truncation.py) mede a mesma ideia em escala maior (o que
segue é saída do script; nada disto é prova).

**Riemann.** A cauda $\psi(x) - x$, normalizada por $\sqrt x$:

| $x$ | $10^3$ | $10^4$ | $10^5$ | $3\cdot10^5$ | $10^6$ | $10^7$ |
|---|---|---|---|---|---|---|
| $(\psi(x)-x)/\sqrt x$ | −0,105 | 0,134 | 0,163 | −0,621 | −0,413 | −0,462 |

O máximo de $|\psi(x)-x|/\sqrt x$ na amostra até $10^7$ é 0,702. Sob a RH, o limite de
Schoenfeld (1976) permite até $\log^2 x/(8\pi) \approx 10{,}3$ nesse ponto.

**BSD.** A inclinação de $\log\prod_{p\le X} N_p/p$ contra $\log\log X$, para
$X \le 60\,000$, ordena os postos corretamente: −0,11; 1,38; 1,95; 2,47 para postos 0,
1, 2, 3. A convergência é lenta. Goldfeld (1982) mostrou que a assintótica
$\prod_{p \le X} N_p/p \sim C(\log X)^r$ é mais forte que a BSD: ela implica a Hipótese
de Riemann para $L(E,s)$.

**Controles: padrões que valem em todo limite calculado e são falsos.**

* Mertens: $\max |M(x)|/\sqrt x = 0{,}472 < 1$ para $10^3 \le x \le 10^7$. A conjectura
  $|M(x)| < \sqrt x$ é falsa (Odlyzko e te Riele, 1985).
* $\pi(x) < \operatorname{li}(x)$ em todo $x$ já calculado (o script confere cinco pontos,
  de $10^3$ a $10^7$).
  Littlewood (1914) provou que o sinal troca infinitas vezes; a primeira troca fica
  abaixo de cerca de $1{,}4 \times 10^{316}$.

## 8. O que este trabalho não faz

* Não prova nem refuta a Hipótese de Riemann, a BSD ou qualquer outro problema do
  Milênio. As equivalências citadas (Davis–Matiyasevich–Robinson; Goldfeld) não estão
  formalizadas.
* Não junta os 8 problemas. Navier–Stokes, Yang–Mills e P vs NP não têm forma conhecida
  de truncamento por primos. Hodge e Beal se ligam à família das funções $L$ apenas
  indiretamente. E, pela P4, compartilhar um padrão não transfere verdade.
* O "truncamento + cauda" aparece em todos os problemas porque é o método geral para
  objetos infinitos: cortar e controlar o resto. Em cada um, a estimativa de cauda que
  falta é o próprio problema, e as estimativas são diferentes:

  | Problema | Truncamento | Estimativa que falta |
  |---|---|---|
  | Riemann | primos até $x$ | $\lvert\psi(x)-x\rvert \le C\,x^{1/2+\varepsilon}$ para todo $x$ |
  | Navier–Stokes | modos de Fourier | energia em alta frequência limitada para todo tempo |
  | Yang–Mills | espaçamento da rede | o gap de massa sobrevive ao limite contínuo |
  | P vs NP | tamanho $n$ dos circuitos | cota inferior para todo $n$ |

## 9. Reprodução

```bash
# Lean 4.19.0 (versão do lean-toolchain); o módulo não usa Mathlib
mkdir -p build/MCore
lean -R lean -o build/MCore/PrimosCaudaTruncamento.olean lean/MCore/PrimosCaudaTruncamento.lean
LEAN_PATH="$PWD/build:$(lean --print-libdir)" lean audit/kernel/PrimosCaudaTruncamentoAudit.lean
# saída esperada na última linha:
# PRIMOS_CAUDA_TRUNCAMENTO_AUDIT_GREEN: 20 teoremas; axiomas ⊆ [propext, Quot.sound, Classical.choice]

python3 PUBLICATION/PAPERS/primos_cauda_truncamento/primes_truncation.py   # numpy, scipy
```

A compilação leva cerca de 45 s; a maior parte é a contagem de pontos das quatro curvas
no kernel.

## Referências

* M. Davis, Yu. Matiyasevich, J. Robinson, "Hilbert's tenth problem: Diophantine
  equations: positive aspects of a negative solution", *Proc. Sympos. Pure Math.* 28
  (1976), 323–378. Enunciado reproduzido em A. Nayebi,
  [arXiv:2311.09464](https://arxiv.org/abs/2311.09464), Teorema 2, e em
  [M. Davis, FOM, jan. 2017](https://cs.nyu.edu/pipermail/fom/2017-January/020249.html).
* H. Hasse, "Zur Theorie der abstrakten elliptischen Funktionenkörper I–III",
  *J. reine angew. Math.* 175 (1936).
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Hermann
  (1948).
* P. Deligne, "La conjecture de Weil. I", *Publ. Math. IHÉS* 43 (1974).
* H. Davenport, H. Heilbronn, "On the zeros of certain Dirichlet series", *J. London
  Math. Soc.* 11 (1936).
* B. J. Birch, H. P. F. Swinnerton-Dyer, "Notes on elliptic curves II", *J. reine angew.
  Math.* 218 (1965).
* D. Goldfeld, "Sur les produits partiels eulériens attachés aux courbes elliptiques",
  *C. R. Acad. Sci. Paris* 294 (1982).
* L. Schoenfeld, "Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II",
  *Math. Comp.* 30 (1976).
* A. M. Odlyzko, H. J. J. te Riele, "Disproof of the Mertens conjecture", *J. reine
  angew. Math.* 357 (1985).
* J. E. Littlewood, "Sur la distribution des nombres premiers", *C. R. Acad. Sci. Paris*
  158 (1914).
