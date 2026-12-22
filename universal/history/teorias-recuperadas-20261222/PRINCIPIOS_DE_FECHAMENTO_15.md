# Quinze princípios de fechamento

Nota de pesquisa recuperada da síntese de 21/12/2026, preservando a numeração. Esta publicação reúne regras, critérios condicionais, definições e propostas; não é uma lista de novos axiomas nem uma certificação Lean. Na Lei 05, `ProofOf` precisa ser válida na interpretação em uso. Na Lei 08, pressupõe-se um resíduo não negativo. Na Lei 12, a implicação de conservatividade é a propriedade a demonstrar. Na Lei 15, o termo `h` é uma entrada real da construção, não gerado pela notação.

## Lei 01 — Composição demonstrativa

\[
(A\Rightarrow B)\land(B\Rightarrow C)
\Rightarrow(A\Rightarrow C)
\]

Permite comprimir cadeias existentes.

## Lei 02 — Convergência por múltiplas origens

\[
(A\Rightarrow C)\land(B\Rightarrow C)
\land(A\lor B)\Rightarrow C
\]

Não exige uma origem demonstrativa exclusiva.

## Lei 03 — Transporte de equivalência

\[
(A\Leftrightarrow B)\land A\Rightarrow B
\]

Uma demonstração pode ser transportada entre estruturas comprovadamente equivalentes.

## Lei 04 — Exclusão por incompatibilidade

\[
(A\Rightarrow B)\land\neg B
\Rightarrow\neg A
\]

Permite fechar uma investigação pela refutação.

## Lei 05 — Independência das rotas

\[
\left(\exists\pi,\ \mathrm{ProofOf}(\pi,P)\right)
\Rightarrow P
\]

Uma única demonstração válida é suficiente, independentemente das demais rotas.

## Lei 06 — Separação dos estados

\[
\neg\mathrm{Verified}(P)
\not\Rightarrow\neg P
\]

Não demonstrado não significa falso. Isso preserva a distinção entre desconhecido, indeterminado e refutado.

## Lei 07 — Dissipação residual

\[
D_n\geq0,\qquad D_{n+1}\leq D_n
\]

\[
\sum_{n=0}^{\infty}(D_n-D_{n+1})
=D_0-D_\infty
\]

A dissipação total equivale ao limite zero, mas precisa ser demonstrada para cada aplicação concreta.

## Lei 08 — Contração convergente

\[
D_{n+1}\leq qD_n,\qquad 0<q<1
\]

\[
\Rightarrow\lim_{n\to\infty}D_n=0
\]

A implicação é válida; encontrar tal contração para um problema específico é uma questão matemática distinta.

## Lei 09 — Fechamento por aproximação arbitrária

\[
D\geq0\land
(\forall\varepsilon>0,\ D\leq\varepsilon)
\Rightarrow D=0
\]

Permite utilizar qualquer construção que produza cotas arbitrariamente pequenas.

## Lei 10 — Exclusão de circularidade

\[
(P\Rightarrow P)\not\Rightarrow P
\]

Uma cadeia autorreferente não constitui uma demonstração terminal.

## Lei 11 — Compressão demonstrativa

Proposta de otimização\:

\[
\pi^*=
\arg\min_{\pi\in\mathcal P_{\mathrm{válidas}}}
C(\pi)
\]

Seleciona a cadeia de menor custo entre as demonstrações válidas encontradas, quando o mínimo existe.

## Lei 12 — Expansão conservativa

Uma nova estrutura lógica deve preservar os resultados anteriores quando for apresentada como extensão conservativa\:

\[
\mathcal L_0\subseteq\mathcal L_1
\]

\[
\mathcal L_1\vdash P
\Rightarrow\mathcal L_0\vdash P
\]

para enunciados \(P\) da linguagem original. Essa propriedade precisa ser demonstrada, não presumida.

## Lei 13 — Fechamento conjunto

\[
\bigwedge_{i=1}^{7}P_i
\]

A conclusão positiva conjunta exige uma demonstração válida de cada enunciado.

## Lei 14 — Resolução por prova ou refutação

\[
\mathrm{Resolved}(P)
:=
\mathrm{Proof}(P)\oplus\mathrm{Proof}(\neg P)
\]

Aqui, os termos representam evidências demonstrativas efetivamente disponíveis, e não apenas a aplicação abstrata do terceiro excluído.

## Lei 15 — Testemunha terminal

\[
h:\mathrm{VERIFIED\_INDEX}(I)
\]

\[
\boxed{
\langle I,h\rangle:\mathrm{FINAL\_ROOT}(S)
}
\]

É o ponto de fechamento da arquitetura.
