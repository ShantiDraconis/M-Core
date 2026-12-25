# Lacunas da rota externa de RH (grh-lean) e correspondência com o M-Core

Só as lacunas e onde cada uma aparece. Nenhum código, lema ou prova externa entra no M-Core. Correspondência não é equivalência matemática: só 'exata' afirmaria o mesmo enunciado, e nenhuma linha foi marcada assim.

## Auditoria (só leitura)

- **Alvo:** lsernau/grh-lean, commit 72fead1 (2026-11-25), único commit do clone.
- **Enunciado final:** `riemannHypothesis : RiemannHypothesis`, o tipo da própria Mathlib, sem redefinição local.
- **Varredura:** 805 arquivos, 0 `sorry`, `axiom`, `opaque`, `implemented_by`, `unsafe`, `native_decide`, `addDecl`; 15 `admit` só em comentários.
- **Axiomas:** `propext`, `Classical.choice`, `Quot.sound` (log do Railway de 2026-12-09, conferido hoje).
- **Não verificado aqui:** os replays independentes que o README cita, e aceitação pela comunidade.

## Tabela

| Lacuna | Onde está na rota externa (72fead1, 2026-11-25) | Onde está no M-Core | Data no M-Core | Kernel | Correspondência | Obrigação própria |
|---|---|---|---|---|---|---|
| LX-GRH-01: Passagem do semiplano Re s > 1/2 sem zeros para os zeros na reta crítica, pela simetria s ↦ 1 − s | `grh/src/New/Main.lean`: `New.zeros_on_line, New.zeta_zeros_on_line` | `atk-kernel/ATK/ForaDaLinha.lean; atk-kernel/ATK/ZetaSimetria.lean`: ForaDaLinha.riemann_iff_vazio, ForaDaLinha.lado_direito; simetrias de ζ em ZetaSimetria | 2026-10-14 (cca5d4b5) | COMPILADO | parcial | PROOF_REQUIRED |
| LX-GRH-02: Lema de Landau (forma de Pringsheim): transformada de uma f ≥ 0 que continua analiticamente converge até a singularidade | `grh/src/Lib/Analytic/Landau.lean`: `IsPolar.landau` | `atk-kernel/ATK/ZeroClasses/Unilateral.lean`: ZeroClasses.Unilateral.landau | 2026-10-27 (b7f16721) | COMPILADO | parcial | PROOF_REQUIRED |
| LX-GRH-03: Critério unilateral: uma cota de um lado só para uma soma de primos com pesos exclui zeros à direita do expoente | `grh/src/New/Reduction/Zeros/Criterion.lean`: `New.LFunction_ne_zero_of_primeRemainder_le` | `atk-kernel/ATK/ZeroClasses/Unilateral.lean; atk-kernel/ATK/ZeroClasses/PiUnilateral.lean`: semZeros_of_psi_le, semZeros_of_mertens_le, rh_iff_psi_le; semZeros_of_cimaTheta, semZeros_of_cimaPi | 2026-10-27 (b7f16721) | COMPILADO | parcial | PROOF_REQUIRED |
| LX-GRH-04: A cota de um lado em si, com expoente −1/2 + ε (a parte com a força de RH) | `grh/src/New/Reduction/OneSidedBound.lean`: `New.eventually_primeRemainder_le_rpow` | `atk-kernel/ATK/ZeroClasses/Unilateral.lean`: lado direito de rh_iff_psi_le (∀ ε > 0, ψ(N) − N ≤ A(N + 1)^(1/2 + ε) + K) | 2026-10-27 (b7f16721) | COMPILADO | parcial | OPEN_MATH |
| LX-GRH-05: Redução do resto em x ao resto total dos dados mais o teorema dos números primos num ponto muito maior | `grh/src/New/Reduction/OneSidedBound.lean`: `New.Data.primeRemainder_le` | nenhum | — | — | sem correspondente | PARAMETER_UNRESOLVED |
| LX-GRH-06: Existência de dados admissíveis em escalas x ≪ x₁ ≪ b para todo x grande | `grh/src/New/Reduction/Data/Existence.lean`: `New.eventually_exists_data` | nenhum | — | — | sem correspondente | WITNESS_REQUIRED |
| LX-GRH-07: Desigualdade principal: tamanho contra divisibilidade de um determinante de formas | `grh/src/New/Reduction/MainInequality.lean`: `New.star_inequality` | nenhum | — | — | sem correspondente | PARAMETER_UNRESOLVED |
| LX-GRH-08: Teorema A: formas curtas geram (cota de tamanho e de índice) | `grh/src/New/Reduction/ShortAndEnough.lean`: `New.Data.span_short_integralRamified_eq_top, New.Data.indexLe_normalizedPoincare` | nenhum | — | — | sem correspondente | PARAMETER_UNRESOLVED |
| LX-GRH-09: Teorema B: formas suficientes (segundo momento) | `grh/src/New/Reduction/ShortAndEnough.lean`: `New.Data.enough_forms` | nenhum | — | — | sem correspondente | PARAMETER_UNRESOLVED |
| LX-GRH-10: Teorema C: formas integrais são longas (cota inferior do determinante) | `grh/src/New/Determinant/Twist/LongForms.lean`: `New.Data.integral_forms_long` | nenhum | — | — | sem correspondente | PARAMETER_UNRESOLVED |

Datas do M-Core são as do commit que criou o arquivo, ancestral do main. A data de push no GitHub não foi conferida.
