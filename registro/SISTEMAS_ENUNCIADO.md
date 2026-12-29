# Sistemas de enunciado 𝔈 = ⟨𝒟, 𝒩, ℒ, 𝒪, 𝒱, ℐ, Θ, ℛ, 𝒯, 𝒞⟩

Fonte: `atk-kernel/ATK/Sistemas/Leis.lean` e `atk-kernel/ATK/Sistemas/Enunciados.lean`, aceitos pelo kernel em 17d286fb (axiomas padrão). Reformulação apenas: nenhum resíduo foi provado nulo, e cada sistema só substitui o enunciado clássico com a fidelidade aceita pelo kernel.

Leis compartilhadas aceitas pelo kernel: compressão multiplicativa (`compressao_produto`, `compressao_anula`), anulação de defeito (`defeito_vazio_iff`, `defeito_nat_zero_iff`), lacuna espectral (`lacuna_pos`), transferência hiper-real (`tendsto_iff_hyper`, `tendsto_iff_hyper_seq`). Obrigações antigas descarregadas no kernel em f726bcab: `compressao_reciproca`, `compressao_iff` (D_N → 0 ⇔ Σ a_n = ∞), `expoente_polinomial`, e a lei `lei_NlogN` (a_N ≥ c/(N log N) ⇒ D_N → 0). Para Báez-Duarte, a cota concreta a_N ≥ c/(N log N) continua PROOF_REQUIRED.

| Problema | Resíduo ℛ | Anula | Consumidor | Fidelidade |
|---|---|---|---|---|
| RH | D_N (distância de Báez-Duarte ao quadrado), a_N = 1 − D_{N+1}/D_N | `Tendsto DN atTop (𝓝 0)` | `RiemannHypothesis` | PARCIAL (lado provado aceito pelo kernel): anula ⇒ RH provado (baezDuarteCriterion); RH ⇒ anula é a obrigação FielReciproca (PROOF_REQUIRED) |
| Beal | configurações admissíveis primitivas (mdc = 1) | `∀ admissível, 1 < mdc(A,B,C)` | `BealConjecture` | PROVADA E ACEITA PELO KERNEL: fiel (sai da definição via one_lt_gcd_iff) |
| NS | enstrofia sem cota a priori | `EnstrophyAPrioriBound M` | `ClayStatementA M` | PARCIAL (lado provado aceito pelo kernel): anula ⇒ Clay(A) sob a ponte B3; recíproca PROOF_REQUIRED (FielCompleta) |
| PNP | SAT ∈ P | `SATNotInP modeloPNP SAT` | `PneNP modeloPNP` | PROVADA E ACEITA PELO KERNEL: fiel (pnp_separate_exact); Γ < ∞ ⇔ cota polinomial provada (expoente_polinomial) |
| Hodge | ℛ_H(X,p) = {α Hodge, não algébrica} | `∀ X p, ℛ_H(X,p) = ∅` | `HodgeConjecture M` | PROVADA E ACEITA PELO KERNEL: fiel (defeito_vazio_iff) |
| BSD | Δ_rank(E) = |ord L − rank| e a fórmula forte | `∀ E, Δ_rank = 0 ∧ fórmula forte` | `BSDFull M` | PROVADA E ACEITA PELO KERNEL: fiel_posto e fiel |
| YM | lacuna Δ = inf(σ(H) ∖ {0}) | `∀ G compacto simples, ∃ T, Δ > 0` | `ClayYM M` | PROVADA E ACEITA PELO KERNEL no modelo: fiel é Iff.rfl; a ligação do modelo ao espectro de H (L5) segue aberta |

Navier–Stokes: o balanço dE/dt = 2V − 2νD é o da enstrofia E = ‖ω‖², com V = ∫ω·Sω (estiramento de vórtices) e D = ‖∇ω‖². Para a energia cinética ½‖u‖² sem força, d/dt ½‖u‖² = −ν‖∇u‖².
