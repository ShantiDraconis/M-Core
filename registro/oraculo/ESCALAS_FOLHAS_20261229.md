# Resíduos das 11 folhas como comparação de escalas (29/12/2026)

| Folha | Funcional | Alvo | Tipo de zero | Cota exata que falta | Estado |
|---|---|---|---|---|---|
| rh | R_RH = D_N (Baez-Duarte), D_N >= 0 e antitona | D_N -> 0 (zero com resto); equivalente: ResiduoRHDLVP T para todo T (faixa 1/2 < sigma < 1 - c/log(T+3) sem zeros) | com resto / infinitesimal | nenhuma cota de D_N com taxa: qualquer taxa D_N = O(eps_N) com eps_N -> 0 ja e a folha | OPEN_MATH |
| beal | R_Beal = numero de solucoes primitivas nos triplos ResidualFinal | R_Beal = 0 (zero exato cardinal) | exato (cardinal) | para cada triplo residual, ausencia de solucao primitiva com bases ilimitadas; nenhuma cota de altura das solucoes esta provada | OPEN_MATH |
| nsO3 | sup_t enstrofia(u0,t) | sup < infinito para todo dado suave (finitude, nao zero) | finitude (E-real < top) | cota a priori uniforme da enstrofia para dados grandes; a cota e a folha | OPEN_MATH |
| pnp | card(NP minus P) no modelo | card > 0 (separacao) | separacao certificada (cardinal positivo) | cota inferior superpolinomial para SAT; nenhuma conhecida | OPEN_MATH |
| bsdB6 | ponte Gross-Zagier-Kolyvagin | teorema publicado; falta formalizacao (pontos de Heegner, sistemas de Euler) | exato | porte de GZK; nao ha formalizacao Lean publica | VERIFIED_EXTERNAL ausente; PROOF_REQUIRED |
| bsdO6 | |posto analitico - posto| para toda E/Q | diferenca 0 exata (inteiro) | exato (inteiro) | posto analitico >= 2 (RankOpen) sem metodo conhecido | OPEN_MATH |
| bsdO7 | defeito da formula refinada | 0 exato | exato | finitude de Sha e formula para toda E | OPEN_MATH |
| hodgeB5 | fidelidade do modelo de Hodge | modelo fiel (Smooth, IsProper sobre Spec C) | exato | cohomologia de de Rham/Betti e decomposicao de Hodge ausentes na Mathlib | PROOF_REQUIRED |
| hodgeO5 | defeito algebrico (classes de Hodge nao algebricas) | card = 0 | exato (cardinal) | conjectura de Hodge propriamente dita | OPEN_MATH |
| ymB7 | fidelidade da reconstrucao de Osterwalder-Schrader | modelo fiel | exato | construcao de medida 4D nao trivial | PROOF_REQUIRED |
| ymO8 | margem espectral sup{Delta : gap >= Delta} | margem > 0 (separacao certificada delta) | separacao certificada (E-real > 0) | gap de massa em 4D | OPEN_MATH |

Regra anticircular: uma cota que já implica a folha não conta como premissa mais fraca. Clássico 0/7.
