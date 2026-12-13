# RH / G02 — A cota do operador de bloco independe da largura do bloco

Escopo: estimativa superior incondicional do operador de síntese no modelo aritmético com cauda nula. Demonstração em texto, ainda sem build Lean. Não é uma estimativa inferior das correlações, nem uma prova de G02.

Use os pesos w_m=1/[m(m+1)] e os geradores φ_k(m)=(m mod k)/k, k≥2. Seja V_N o espaço dos primeiros geradores restritos, P_N a projeção ortogonal, r_N o resíduo ótimo, E_N=‖r_N‖². Para N<k≤M, ponha u_k=(I−P_N)φ_k e z_k=⟨r_N,u_k⟩.

## 1. Norma uniforme por teste de Schur

Na identificação da norma ponderada com a norma ℓ² usual, a matriz do operador de síntese tem entradas H_mk=√w_m φ_k(m). Como φ_k(m)≤min(1,m/k) e √w_m≤1/m, vale

    0 ≤ H_mk ≤ 1/max(m,k) = B_mk.

Para p_k=k^(-1/2), a soma ponderada de cada linha da matriz B satisfaz

    Σ_k B_mk p_k
      = (1/m) Σ_(k≤m) 1/√k + Σ_(k>m) 1/k^(3/2)
      ≤ 2/√m + 2/√m = 4p_m.

As duas cotas seguem por comparação com as integrais das funções decrescentes x^(-1/2) em (0,m] e x^(-3/2) em [m,∞). A simetria de B dá a mesma cota para as colunas.

Para um vetor finito a, aplique Cauchy–Schwarz em cada linha:

    (Σ_k B_mk |a_k|)^2
       ≤ (Σ_k B_mk p_k) (Σ_k B_mk |a_k|^2/p_k).

Somando em m e usando as duas cotas ponderadas, resulta ‖Ha‖²≤16‖a‖². Restringir o conjunto de índices e aplicar I−P_N não aumenta a norma. Portanto a matriz de Gram do bloco projetado tem norma no máximo 16, **independentemente de N e M**. Pode-se combinar isso com a cota de traço já existente para usar min{16, 2 log(M/N)}.

## 2. Consequência para a cota que falta

Se U é a síntese por u_k, z=U*r_N. Como ‖U‖≤4, a projeção do resíduo na imagem de U captura pelo menos ‖z‖²/16 (pois U* anula a parte perpendicular à imagem). Essa projeção é precisamente o que se ganha ao passar de N para M. Assim,

    E_N − E_M ≥ ‖z_(N,M)‖²/16.

Em particular, para M=N², **‖z_(N,N²)‖²≥8E_N** é uma condição suficiente para redução pela metade. A conta por traço, sozinha, exigia ‖z_(N,N²)‖²≥E_N log N. A nova condição é menos exigente quando log N>8; a menor das duas pode ser usada em qualquer N.

Isso ainda **não prova** que a condição de captura ocorra nos blocos concretos. O passo restante é uma cota **inferior** para as correlações (ou diretamente para a energia capturada no bloco ou acumulada), não uma cota superior para a norma de Gram. Nenhuma hipótese de RH foi usada para a cota superior deste documento.

Referência interna para a redução por bloco original: [RestrictedCaptureCorrection](https://github.com/ShantiDraconis/-m-core-mathematical-core/blob/488054babf8b83fea4bc5c978a7a12369c9c6fda/Problems/Riemann/RestrictedCaptureCorrection.md).
