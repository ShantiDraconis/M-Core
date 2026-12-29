# Coexistência nas 11 folhas (29/12/2026)

Cada folha é `∀ j, G j`. Peça provada no kernel coexiste com a folha sem citá-la; o resto é o resíduo, com nome próprio. Delta: 0.

| Campo | Peças | Provadas no kernel | Resíduo | Teste anticircular |
| --- | --- | --- | --- | --- |
| `rh` | Z σ₀ (semiplano Re s ≥ σ₀ sem zeros), σ₀ > 1/2 | σ₀ ≥ 1 (Z_um, Z_mono) | `ResiduoRH: ∀ σ₀, 1/2 < σ₀ < 1 → Z σ₀` (`rh_iff_residuo`) | aceita: peças em cadeia (Z_mono), cada Z σ₀ com σ₀ < 1 só implica as de cima |
| `beal` | PecaBeal x y z (triplo de ResidualFinal) | nenhuma dentro do resíduo (os triplos com mdc ≥ 3 já saíram antes) | `ResiduoBeal: ∀ triplo residual, PecaBeal` (`beal_iff_residuo`) | aceita: infinitos triplos, nenhum conhecido que implique os outros |
| `nsO3` | PecaNS u₀ (dado inicial) | nenhuma no kernel | `∀ u₀, PecaNS modeloNS u₀` (`ns_iff_pecas`) | aceita: um dado inicial não implica os outros |
| `pnp` | função característica χ de SAT | nenhuma | `a própria folha` (`pnp_chi_unica`) | rejeitada: só existe uma χ (pnp_chi_unica), então a peça única é a folha; falta decompor por máquina |
| `bsdB6` | PecaB6 E (curva, posto analítico ≤ 1) | nenhuma no kernel | `∀ E, PecaB6 E` (`b6_iff_pecas`) | aceita; coexiste com O6 curva a curva (b6_o6_coexistem) |
| `bsdO6` | PecaO6 E (posto analítico ≥ 2) | nenhuma no kernel | `∀ E, PecaO6 E` (`o6_iff_pecas`) | aceita |
| `bsdO7` | PecaO7 E (fórmula refinada) | nenhuma no kernel | `∀ E, PecaO7 E` (`o7_iff_pecas`) | aceita |
| `hodgeB5` | PecaB5 X p (p ≤ 1 ou dim X ≤ p + 1) | nenhuma no kernel | `∀ X p, PecaB5 X p` (`b5_iff_pecas`) | aceita; depende do modelo H |
| `hodgeO5` | PecaO5 X p (2 ≤ p ≤ dim X − 2) | nenhuma no kernel | `∀ X p, PecaO5 X p` (`o5_iff_pecas`) | aceita; depende do modelo H |
| `ymB7` | PecaB7 G (grupo) | nenhuma no kernel | `∀ G, PecaB7 G` (`b7_iff_pecas`) | aceita; coexiste com O8 grupo a grupo (b7_o8_coexistem) |
| `ymO8` | PecaO8 G (grupo compacto simples) | nenhuma no kernel | `∀ G, PecaO8 G` (`o8_iff_pecas`) | aceita; depende do modelo Y |

Lei geral: `coexistencia` e `rejeicao_peca_unica`. Limite: o resíduo inteiro é sempre equivalente à folha (`ATK.MapaLacunas.sem_elo_estritamente_mais_fraco`); a decomposição localiza o que falta.
