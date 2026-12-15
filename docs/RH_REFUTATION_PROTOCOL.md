# RH: protocolo de confronto e refutação

## Fixar o alvo

O alvo é a proposição clássica da Mathlib, não uma definição alternativa: todo zero não trivial da zeta tem parte real \(1/2\). O [lote 025](FINAL_ROOT_CERTIFICATES_RH_025.json) registra o termo externo na revisão \(976198e\), dependência GRH \(72fead1\). Uma prova clássica válida de \(P\) e outra de \(\neg P\) para a mesma proposição, nas mesmas premissas, não podem coexistir em uma teoria consistente. Se um painel reunir evidências nos dois sentidos, o estado é conflito a auditar, não simultânea verdade clássica.

## Dois testes decisivos

1. **Zero genuíno fora da reta.** Construir um retângulo fechado \(R\) contido na faixa \(1/2<\Re s<1\). Certificar que \(\zeta\) não se anula na borda e que a curva \(\zeta(\partial R)\), orientada positivamente, tem enrolamento inteiro positivo em torno da origem. Como não há polo em \(R\), o princípio do argumento certificaria pelo menos um zero interior. Aproximação pequena de \(|\zeta|\), sem contagem certificada, não basta.
2. **Piso positivo no resíduo genuíno.** Produzir um funcional linear contínuo \(\ell\) no espaço \(L^2(0,\infty)\) (complexificado, se necessário), tal que \(\ell(\rho_k)=0\) para todo \(k\ge1\) mas \(\ell(\chi)\ne0\), para \(\rho_k(t)=\{1/(kt)\}\), \(\chi=1_{(0,1]}\). Então, para todo vetor finito \(c\),
   \[
   \left\|\chi-\sum_k c_k\rho_k\right\|_2^2
   \ge \frac{|\ell(\chi)|^2}{\|\ell\|^2}>0.
   \]
   Isso daria um piso uniforme para \(D_N\), contrário à convergência deduzida da [equivalência formal](https://github.com/ShantiDraconis/M-Core/blob/987a78dc18351717aa91d02250e510bdc3419d39/atk-kernel/ATK/NecessidadeRH.lean#L385-L401) quando se usa a prova externa. O [lema histórico de barreira](https://github.com/ShantiDraconis/M-Core/blob/ba5cde4b588ac7dbfedbe9980b4d5808f934829f/atk-kernel/ATK/BarreiraZero.lean#L195-L204) já fornece um piso se houver um zero; não produz esse zero.

## Lema de triagem: um funcional truncado perto de zero não serve

Suponha \(\ell(f)=\int_0^\infty h(t)f(t)\,dt\), com \(h\in L^2\), e \(h=0\) a.e. em \((0,1/(M+1)]\) para \(M\ge1\). Defina \(A=\int_0^\infty h(t)\,dt/t\), que é finito por Cauchy–Schwarz com o corte inferior, e \(a_m=\int_{1/(m+1)}^{1/m}h(t)\,dt\) para \(1\le m\le M\). A identidade
\[
\ell(\rho_k)=A/k-\sum_{m=1}^M a_m\lfloor m/k\rfloor
\]
vem de \(\{1/(kt)\}=1/(kt)-\lfloor 1/(kt)\rfloor\): na célula de índice \(m\) a parte inteira vale \(\lfloor m/k\rfloor\) a.e., e para \(t>1\) vale zero. Caso \(\ell(\rho_k)=0\) para todo \(k\), tomar \(k=M+1\) dá \(A=0\). Tomar \(k=M,M-1,\dots,1\), nessa ordem, anula cada \(a_k\), pois os índices maiores já foram eliminados, os menores têm parte inteira zero e o coeficiente diagonal é 1. Logo \(\ell(\chi)=\sum_{m=1}^M a_m=0\), o que impede a refutação por essa classe de testemunhas.

O lema exclui o uso de uma quantidade finita de células com corte inferior positivo, mesmo permitindo uma cauda arbitrária em \((1,\infty)\); não exclui funcionais com suporte que acumula em zero. Demonstração em texto, ainda não submetida ao kernel.

## Como interpretar um resultado

Um contraexemplo a uma premissa auxiliar, numa versão aproximada ou num modelo diferente, não é uma refutação de RH. Se aparecer uma contradição, pinam-se os dois SHAs e se verificam o tipo exato, a semântica, as hipóteses e os axiomas transitivos antes de atribuir a falha. Estado: nenhum zero externo certificado, nenhum funcional separador encontrado, nenhuma falha identificada na prova importada.

## Rotas de refutação recuperadas do histórico ShantiDraconis

- **28/09/2026 21:08:32 UTC, [b24a824, Riemann.lean linhas 23–57](https://github.com/ShantiDraconis/M-Core/blob/b24a82498222534e63ed0df0e1ebbb60737303dd/lean/MCore/FinalFail/Semantic/Riemann.lean#L23-L57).** Define um testemunho com zero genuíno fora da reta e prova \( \neg\mathrm{RH}\leftrightarrow\operatorname{Nonempty}(\texttt{RiemannOffCriticalZero}) \). O conversor de \(\neg\mathrm{RH}\) para uma testemunha recebe \(\neg\mathrm{RH}\) como entrada; não produz um contraexemplo por si.
- **04/11/2026 07:07:29 UTC, [f03e613, Identidades.lean linhas 162–170](https://github.com/ShantiDraconis/clay-riemann-proof/blob/f03e6139b34de12d49d4aeb0baf9d5aa2961c89e/ClayRiemannProof/Identidades.lean#L162-L170).** `robin_refuta` e `lagarias_refuta` traduzem uma violação aritmética finita em \(\neg\mathrm{RH}\). As assinaturas recebem o critério clássico e o inteiro que viola a desigualdade com prova da violação.
- **05/11/2026 22:04:57 UTC, [664959e, WeilRota.lean linhas 48–88](https://github.com/ShantiDraconis/clay-riemann-proof/blob/664959ec84a74531c442e15c5bb32d189e128a0c/ClayRiemannProof/WeilRota.lean#L48-L88).** `nao_rh_iff` formaliza a rota de uma função-teste de suporte finito com \(W(g)<0\). O campo `ProgramaDeWeil.criterio` fornece a equivalência para a forma em questão. Para aplicar à zeta clássica, falta ligar a forma concreta a esse critério e certificar a negatividade.
- **21/11/2026 13:12:18 UTC, [c9eeb65, comparação com Alpöge](https://github.com/ShantiDraconis/atk-riemann-public/blob/c9eeb654b0b4aa5e094462d374d43d1323d598bf/research/riemann-alpoge-comparison/README.md#L1-L15).** Confronto pós-anúncio já documentado no projeto: Landau–Pringsheim e a cota unilateral global de \(\psi(N)-N\) foram registrados em 27/10. A nota distingue essa premissa global do controle localizado e suavizado na outra rota; não prova equivalência entre os dois nem aponta um contraexemplo.
