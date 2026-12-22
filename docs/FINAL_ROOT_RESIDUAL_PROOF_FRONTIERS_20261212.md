# FINAL_ROOT matemático — limites das provas e próximos termos

Base: `373ab9006c712edfefd294074f46c7a24fc77d91`, fila `docs/FINAL_ROOT_RESIDUAL_WORK_QUEUE.json`.
O certificado operacional não é uma prova das conjecturas. Esta nota não altera os estados terminais.

| Campo | Primeiro termo que precisa ser construído ou transportado |
| --- | --- |
| Beal O2 | `ATK.Termos.Beal.produtor` (a exclusão residual de `BealFermatDescent`); o caso de suporte de defeito não vazio não foi excluído. |
| Navier–Stokes O3 | `NS.produtorO3 ATK.LigacaoNS.modeloNS`: cota de enstrofia em `[0,T)`, independente de t, para os dados admissíveis. B3 não é essa cota. |
| P vs NP O4 | `PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT`: todo decisor polinomial no modelo fixado falha em pelo menos uma entrada. `ATK.ObligationsClosed.B4` já fornece Cook–Levin; não recriar. |
| BSD modularidade | Continuação inteira para toda curva, coincidindo com a série da Mathlib em Re(s)>3/2. A ordem finita pode ser obtida por `LigacaoBSDTestes.modularidade_de_continuacao` se houver convergência absoluta em algum ponto. |
| BSD B6 | Transportar os resultados Gross–Zagier/Kolyvagin com as hipóteses reais e a identificação dos postos no mesmo `modeloCompleto`, para posto analítico ≤1. |
| BSD O6 | Igualdade dos postos para toda curva no ramo de posto analítico ≥2. |
| BSD O7 | Finitude de Sha e igualdade exata do coeficiente líder para toda curva. |
| Hodge B5 | Casos clássicos em um modelo fiel: construção do mapa de ciclo, Lefschetz (1,1) e compatibilidade com produto por hiperplano. Resolver a diferença de universos entre `ClosedMath.Models` e `HodgeOficial.modelo`, sem recorrer a um modelo de brinquedo. |
| Hodge O5 | Ciclos reais para a parte primitiva racional em codimensão intermediária, já a partir das classes (2,2) em variedades de dimensão quatro. |
| Yang–Mills B7 | Além da metade temporal já presente em `OSProcesso` e `OSTransferencia`, falta a reconstrução relativística de Wightman e a identificação no modelo genuíno L5. |
| Yang–Mills O8 | Para cada grupo compacto simples, construir o limite contínuo 4D com axiomas OS e taxa exponencial positiva no mesmo setor físico. O adaptador B60 exige esses dados mas não os fornece. |

## Beal: exclusão parcial em texto, usando teoremas publicados

Para um primo p ≥ 5, suponha suporte ímpar de defeito vazio no sentido da construção 012. Então todos os termos são potências p-ésimas, salvo possivelmente o termo da única base par, da forma 2^r W^p com 1 ≤ r < p, onde e·v₂(base)=pm+r e W=2^m u^e. No caso sem termo excepcional, aplica-se Fermat. Quando r ≥ 2, absorva os sinais nas bases (p é ímpar) e aplique o [teorema 3 de Ribet](https://math.berkeley.edu/~ribet/Articles/acta.pdf). Para r=1, e≥3 e v₂≥1 dão pm+1≥3, logo m≥1 e W é par. A mesma forma assinada é excluída pela cláusula par de Ribet; também se pode usar [Darmon–Merel, teorema principal 1](https://www.math.mcgill.ca/darmon/pub/Articles/Research/18.Merel/paper.pdf). A coprimalidade é herdada das bases. Como a forma é assinada, a posição do termo ponderado não importa. Isso cobre o ramo ponderado deixado aberto na nota 013 sob a restrição explícita p≥5, não o suporte não vazio nem a conjectura.

## BSD: cota e convergência no semiplano inicial

Para uma curva de boa redução em F_p, cada x tem no máximo dois y, pois o polinômio em y é mônico de grau dois, inclusive em característica dois. Juntando o ponto no infinito, 1≤#E(F_p)≤2p+1. A cota de traço |p+1−#E(F_p)|≤p e sua passagem à recorrência já têm termos Lean no [PR 208](https://github.com/ShantiDraconis/M-Core/pull/208); a contagem de pontos e a identificação dos coeficientes da LFunction ainda não foram fechadas no kernel. Em texto, a expansão do inverso do polinômio dá a recorrência nos primos bons, ±1 potências na redução multiplicativa, e zero em graus positivos na redução aditiva. Com a multiplicatividade, obtém-se |a_n|≤n². Em s=4 o módulo dos termos fica limitado por n^{-2}; isso fornece a hipótese de convergência em texto, sem construir a continuação inteira. Fonte das definições: Mathlib no pin [56a0058](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean).

## Navier–Stokes: condição suficiente, não um novo controle da EDP

Se y≥0 é a enstrofia, a energia já dá sua integrabilidade no tempo. Uma estimativa y'≤C y(1+y)log(e+y) seria suficiente: a função Φ(r)=∫₀ʳ ds/[(1+s)log(e+s)] tende a infinito, e a regra da cadeia dá Φ(y(t))≤Φ(y(0))+C∫₀ᵗ y(s)ds. A desigualdade diferencial para soluções genuínas ainda precisa de prova; uma cota cúbica e a integral finita não bastam.

## Hodge: separar a parte algébrica da primitiva em dimensão quatro

Para uma classe racional (2,2) α, use L=cup por um hiperplano e tome β=(L²:H²→H⁶)⁻¹(Lα). Por Hard Lefschetz e compatibilidade com tipos, β é racional de tipo (1,1), portanto vem de um divisor. Lβ é a classe da interseção desse divisor com um hiperplano. Resta α−Lβ, que é primitiva. Isso resolve a redução em texto, não a existência do ciclo para toda classe primitiva. Referência de escopo: [Deligne](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf).
