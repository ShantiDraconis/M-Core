# As obrigações O1–O8 na estrutura unificada: o que o kernel aceita, o que é observado, o que falta

*Rascunho técnico, 21/12/2026. Conteúdo para os artigos em PDF; não publicado.*
Status de kernel: `registro/CONVERGENCE_STATES_20261221.json` (compilado localmente em Lean 4.35.0 + Mathlib 56a0058; `ATK.Coexistence` conferido contra cópia dos enunciados de `ConflictResolution`, certificação completa pelo gate `unified`).

## O1m — linha RH (`Tendsto DN atTop (𝓝 0)`)

* **Sequência:** `D_N = inf_c ‖χ − Σ_{k≤N} c_k ρ_k‖²` (Báez-Duarte).
* **Convergência provada:** `D_N → D_∞ = inf_N D_N` (`ATK.RiemannConcrete.DN_tendsto_iInf`).
* **Prova e refutação juntas:** `RH ⟺ D_∞ = 0` e `¬RH ⟺ D_∞ > 0`
  (`rh_unificada`, `nao_rh_unificada`), ambas a partir de `ATK.NecessidadeRH.rh_iff_iInf_DN`,
  interno (sem `grh-lean`). Ramo de refutação por margem: `D_N ≥ ε > 0 ⇒ ¬RH`.
* **Observado (CONVERGING):** `D_1500 ≈ 0,0062441`, decrescente, sem margem positiva visível.
* **Falta:** decidir `D_∞`.

## O1 — `UniformLogBound` (`D_N ≤ K/log(N+2)`)

* `O1 ⟺ D_N · log(N+2)` limitada (`O1_iff_limitada`); `O1 ⇒ RH` (`O1_implica_rh`).
* **Conflito RH × O1** (produtor de teorema): `¬(O1 ∧ ∃ε>0, ∀N, D_N ≥ ε)` (`O1_exclui_margem`).
* **Observado:** `D_N·log(N+2) ∈ [0,0442; 0,0474]` para `100 ≤ N ≤ 1500`, perto de
  `2 + γ − log 4π ≈ 0,04619`.
* **Falta:** a cota uniforme; não se sabe se RH ⇒ O1 (taxa exige hipóteses além de RH).

## Componentes compartilhados de `𝒞_RH` (válidos nas duas polaridades)

* `M(T)`, `M_∞` (`ATK.ZeroDeviation`): `0 ≤ M(T) ≤ 1/4`, monótona; `(∀T, M(T)=0) ⟺` todos os
  zeros na linha; `M_∞ > 0 ⇒` testemunha numa altura finita. Formulado para um conjunto abstrato
  `Z` na faixa; a ligação com `riemannZeta` fica como obrigação. Só `M_∞ ≤ 1/4` é registrado.
* Energia `H = F² + uG²` (`ATK.RHEnergyAlgebra`): `det 𝒥 = −2(F_u² + uG_u²)` na interseção,
  `≤ 0` para `u ≥ 0`, `= 0 ⟺ F_u = G_u = 0` para `u > 0` (em `u = 0` vale só `F_u = 0`);
  hessiana `2K·diag(1, 4u)`, `det = 16uK²`, `tr = 2K(1+4u)`. A identidade
  `(log H)_yy + 4u(log H)_uu + 2(log H)_u = 0` é `Δ log|Ξ| = 0` com `u = t²`, clássica.
* Modelo de três polos: `det A₃ = −4b²(a²+b²)((1−a)²+b²)²` (`detA3_vandermonde`), negativo
  sse `b ≠ 0`. **Correção:** no exemplo `p(x) = (x−1)(x−3/4)`, `Q_A(p) = −5/256`, mas
  `Q_B(p) = 0` (não `−3/512`); o polinômio viola só a forma A.
* **Obrigações PROOF_REQUIRED:** (a) teorema abstrato dos momentos: para `S_n = Σ m_j w_j^n`
  com `Σ m_j|w_j| < ∞`, `(∀N, A_N ⪰ 0 ∧ B_N ⪰ 0) ⟺ ∀j, w_j > 0`; (b) a ponte
  `RH ⟺ w_j = 1/λ_j² > 0`, dependente da fatoração de Hadamard de Ξ. Verificação numérica de
  `A_N` para `N` pequeno não detecta falha (os `w_j` de zeros altos são minúsculos); entra só como
  CONVERGING.
* **Condensação nos coeficientes de Ξ (observado):** com `aₙ` dos coeficientes de Ξ,
  `cD₃ = (c² − bd)² − (b² − ac)(d² − ce) ≥ 0` em todas as janelas `n = 0…40` (precisão 50
  dígitos; `atk-kernel/numerics/xi_condensation_n40.json`), e `d² − ce > 0` (Turán). A hipótese
  `2ac ≤ b²` de `minor_three_pos_of_gap` **falha** para `n ≥ 1`, então esse lema não se aplica
  aos coeficientes concretos além de `n = 0`.

## O2 — Beal (`ExclusaoResidualDescida`)

* **Rota Π¹:** `O2 ⟺ ∀ B, bealCaixa B` (`O2_iff_caixas`, via `beal_incondicional`).
  Refutação = uma caixa com contraexemplo; o indicador das caixas converge (provado).
* **Falta:** todas as caixas. A verificação de caixas pequenas no kernel pede uma reformulação
  decidível (primo comum `≤ c`).

## O3 — Navier–Stokes (`EnstrophyAPrioriBound`)

* **Fronteira do modelo de comparação** `y' = −a y + b y³`: abaixo de `b M² < a` toda subsolução
  fica limitada (`ns_regime_abaixo`); no ponto exato `b y₀² = a` a solução é estacionária
  (`ns_ponto_exato`); acima, explosão em tempo finito (`ns_regime_acima`). É fronteira **do
  modelo de comparação**, não de NS.
* **Falta:** derivar `y' ≤ −a y + b y³` de NS no modelo genuíno e remover `b M² < a`.

## O4 — P vs NP (`SATNotInP`)

* Sem sequência interna com `Tendsto`. Cota linear explícita e Shannon (não construtiva) no repo.
* **Falta:** cota superpolinomial para uma família em NP.

## O5 — Hodge, O8 — Yang–Mills

* `PARAMETER_UNRESOLVED`: ligações L3 e L5 não existem na Mathlib; sem modelo canônico, nenhuma
  sequência é fiel.

## O6, O7 — BSD

* **Falta:** o lado analítico (`L(E, s)`, posto analítico) no modelo completo.
