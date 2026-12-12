# W01 e W02: exclusão aritmética e a cota da equação

As duas provas abaixo são em texto, sem nova certificação Lean. A primeira exclui uma subfamília de Beal usando um teorema publicado. A segunda deriva uma estimativa clássica de Navier–Stokes e demonstra que ela, sozinha, não fecha o terminal.

## W01 · Um único primo de defeito

Considere uma solução primitiva de aˣ+bʸ=cᶻ, com bases positivas. Qualquer primo que divida duas bases divide a terceira, logo as bases são coprimas duas a duas. Fixe um primo p≥11 da assinatura reduzida. Chame um primo ℓ de defeito quando p não divide a valoração de aˣbʸcᶻ em ℓ.

Suponha que haja exatamente um primo de defeito, ℓ∈{3,5,7,11,13,17,19,23,29,53,59}, ℓ≠p. Pela coprimalidade, exatamente uma das três parcelas é divisível por ℓ. Todas as outras valorações são múltiplos de p. Fatorando, obtêm-se duas potências p-ésimas e uma parcela ℓʳVᵖ com 1≤r<p, depois de absorver as potências ℓᵖ na base. Como p é ímpar, trocar de lado apenas troca o sinal de uma base: em qualquer orientação a equação vira Uᵖ+ℓʳVᵖ+Wᵖ=0, com U,V,W inteiros não nulos. O [teorema 1 de Ribet](https://math.berkeley.edu/~ribet/Articles/acta.pdf#page=2) exclui exatamente essa situação.

Exemplo de ramo cortado: assinatura (5,7,11), a=3ᵏu¹¹, b=v¹¹ e 11∤k, com bases coprimas duas a duas. O termo c¹¹ não pode introduzir defeito. O corte não exclui suporte misto arbitrário: é uma parte do suporte não vazio, não o produtor LEP.

## W02 · O melhor que a estimativa cúbica, sozinha, implica

Trabalhe na classe de soluções suaves incompressíveis, sem força, em ℝ³, no intervalo em que valem as identidades de energia (com as normas finitas necessárias). Ponha E=‖ω‖₂², D=‖∇ω‖₂² e ν>0. A identidade exata é

    E′/2 + νD = ∫ ω · (∇u)ω.

Por Hölder, pela estimativa L³ de Calderón–Zygmund para ∇u a partir de ω e pela interpolação L³ entre L² e L⁶ seguida de Sobolev,

    |∫ ω · (∇u)ω| ≤ C‖ω‖₃³ ≤ C E^(3/4) D^(3/4).

Young absorve νD/2 e dá E′ ≤ C₀ν⁻³E³ com C₀ absoluto. Isso vem das equações; não assume regularidade global. A identidade de energia da velocidade, por sua vez, controla a integral temporal de E, pois ‖∇u‖₂²=E no caso incompressível.

Fixe k=C₀ν⁻³>0. Se houver um primeiro tempo singular finito T com enstrofia ilimitada (o cenário coberto por B3), para t<T e δ>0:

    d/dt (E+δ)^(-2) ≥ -2k.

Integre de t até uma sequência tⱼ→T com E(tⱼ)→∞, e depois faça δ→0. Resulta

    E(t) ≥ 1/√(2k(T−t)).

Assim, a explosão força ∫₀ᵀE(t)²dt=∞, mas não força ∫₀ᵀE(t)dt=∞. A função escalar E*(t)=1/√(2k(T−t)) já satisfaz E*′=k(E*)³ e tem integral finita. Ela não é solução da PDE: é um contraexemplo à inferência de uma cota uniforme usando **somente** essas duas informações escalares.

Consequência para o ataque: a energia básica e a estimativa cúbica não provam LCDU. É preciso explorar estrutura adicional do termo de estiramento na PDE, ou demonstrar outra estimativa que exclua esse perfil. A cota uniforme continua em aberto. Ver [Robinson–Sadowski, estimativas de enstrofia e tempos singulares](https://arxiv.org/abs/math/0612425).
