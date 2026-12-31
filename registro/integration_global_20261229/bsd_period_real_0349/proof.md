# BSD refinada — período genuíno, cauda orientada e coeficiente real

Para W uma curva de Weierstrass sobre ℚ, g(x)=4x³+b₂x²+2b₄x+b₆ e B₀=1+|b₂|+2|b₄|+|b₆|. O período do modelo é a integral 2/√g sobre g>0, exatamente como definido anteriormente em BSDInvariantes. Se W é elíptica, Δ≠0: um zero de g com quociente polinomial nulo implicaria b₄=−6r²−b₂r, b₆=8r³+b₂r² e, por 4b₈=b₂b₆−b₄², Δ=0. Portanto cada raiz é simples.

Em torno de cada raiz r, g(x)=(x−r)Q(x), Q(r)≠0. A continuidade fornece δ>0 e uma vizinhança com |Q(x)|≥δ. No ramo g>0, 2/√g≤(2/√δ)|x−r|^(−1/2), integrável nos dois lados; no ramo g≤0 a projeção está fora da região positiva. Nos pontos com g≠0 a densidade é localmente limitada. Compactação do intervalo restante e cauda abaixo provam a **integrabilidade total e positividade do período real de todo modelo elíptico**, sem pressupor a fórmula BSD.

Para B≥B₀, g(x)≥x³ no lado positivo e g(x)≤x³ no negativo x≤−B₀. Assim o domínio positivo é a união da parte compacta K_B={g>0}∩[-B₀,B] e (B,+∞). O período é a soma exata das duas integrais; a cauda T(B) satisfaz 0<T(B)≤4/√B. Não é um zero exato em índice finito. A razão g(x)/x³→4 implica, com fronteiras l<4<u, 4/√u≤√B T(B)≤4/√l. Por squeeze, **√B T(B)→2 e T(B)→0**, isto é, T(B)~2 B^(−1/2), sinal positivo. A mesma normalização vale para o erro período−integral(K_B). O caso de período global ainda exige a existência de um modelo minimal global; qualquer escolha elíptica possui integral positiva.

Para a L-função genuína, seus coeficientes inteiros dão conjugação exata da série; transformação dos quocientes de diferenças e unicidade da continuação dão F(conj z)=conj F(z) em todo ℂ. A indução preserva a simetria em todas as derivadas, logo o coeficiente líder é real e não nulo (ordem finita de continuação já demonstrada). A ordem da torção genuína é positiva. eliminam-se a equação imaginária e o denominador do produtor O7, sem alterar a semântica:

Re(coefLider)·|E(ℚ)_tors|² = Ω_E·Reg_E·Tam_E·Nat.card(Ш_E),

com a continuação inteira. Essa identidade implica a fórmula complexa original e finitude de Sha; também força cada fator aritmético estritamente positivo, inclusive período, e portanto existência de modelo minimal global com integral convergente. A identidade universal, B6 GZK e O6 posto alto continuam abertos. O campo original FolhasAbertas.bsdO7 utiliza ExactRealCrossProductGlobal e os consumidores originais foram recompilados.

42 teoremas e 5 definições, 71 declarações auditadas no delta, 2 leanchecker com saída 0, 193 módulos do cache preservados, sem novos imports. Não houve build integral, main merge, deployment, gasto novo ou baixa oficial. FINAL_ROOT 0/7, 563 pendências. Não se atribui demonstração da conjectura a essas propriedades analíticas.
