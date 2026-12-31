# Lacunas da rota externa de RH (grh-lean) e correspondência com o M-Core

Só as lacunas e onde cada uma aparece. Nenhum código, lema ou prova externa entra no M-Core. Correspondência não é equivalência matemática: só 'identidade comprovada' afirmaria o mesmo enunciado, e isso exige um teorema Lean aceito pelo kernel; nenhuma linha está nesse nível.

## Auditoria (só leitura)

- **Alvo:** lsernau/grh-lean, commit 72fead1 (2026-11-25), único commit do clone.
- **Enunciado final:** `riemannHypothesis : RiemannHypothesis`, o tipo da própria Mathlib, sem redefinição local.
- **Varredura:** 805 arquivos, 0 `sorry`, `axiom`, `opaque`, `implemented_by`, `unsafe`, `native_decide`, `addDecl`; 15 `admit` só em comentários.
- **Axiomas:** `propext`, `Classical.choice`, `Quot.sound` (log do Railway de 2026-12-09, conferido hoje).
- **Não verificado aqui:** os replays independentes que o README cita, e aceitação pela comunidade.

## Por etapa

### LX-GRH-01: Passagem do semiplano Re s > 1/2 sem zeros para os zeros na reta crítica, pela simetria s ↦ 1 − s

- **Rota externa:** `grh/src/New/Main.lean`, `New.zeros_on_line, New.zeta_zeros_on_line` (72fead1, 2026-11-25).
- **Nível:** resultado parcial. **Obrigação própria:** PROOF_REQUIRED.
- **resultado parcial:** ShantiDraconis/M-Core `atk-kernel/ATK/ForaDaLinha.lean`, `riemann_iff_vazio, lado_direito`: RH ↔ não existe zero fora da reta; todo zero fora da reta dá um zero com Re s > 1/2. Commit cca5d4b5 (2026-10-14T01:02:10Z); commit sem PR; horário de push não disponível pela API.
- **Falta para a identidade:** estender a ForaDaLinha às L de Dirichlet com o fator gama e a equação funcional; um teorema Lean que derive o enunciado deles do seu

### LX-GRH-02: Lema de Landau (forma de Pringsheim): transformada de uma f ≥ 0 que continua analiticamente converge até a singularidade

- **Rota externa:** `grh/src/Lib/Analytic/Landau.lean`, `IsPolar.landau` (72fead1, 2026-11-25).
- **Nível:** coincidência de método. **Obrigação própria:** PROOF_REQUIRED.
- **coincidência de método:** ShantiDraconis/M-Core `atk-kernel/ATK/ZeroClasses/Unilateral.lean`, `landau`: f ≥ 0 em (1, ∞) e ∫ x^(−s−1) f(x) dx = Φ(s) holomorfa em |s − c| < r ⇒ a integral converge em (c − r, c] e vale Φ(σ). Commit b7f16721 (2026-10-27T11:47:02Z); PR #160 criado 2026-10-27T11:47:06Z.
- **só de nome:** ShantiDraconis/M-Core `atk-kernel/ATK/ZeroClasses/Landau.lean`, `lema de Landau local (rodada 36)`: ‖f′/f(z₀) − Σ_{ρ∈S} m_ρ/(z₀ − ρ)‖ ≤ 16(log M + 1)/R para f analítica no disco. Commit 6eb752bd (2026-10-25T01:10:36Z); PR #109 criado 2026-10-25T01:10:49Z.
- **Falta para a identidade:** versão com continuação meromorfa e polos simples de resíduo ≥ 0; teorema Lean que mostre que a sua é caso particular

### LX-GRH-03: Critério unilateral: uma cota de um lado só para uma soma de primos com pesos exclui zeros à direita do expoente

- **Rota externa:** `grh/src/New/Reduction/Zeros/Criterion.lean`, `New.LFunction_ne_zero_of_primeRemainder_le` (72fead1, 2026-11-25).
- **Nível:** resultado parcial. **Obrigação própria:** PROOF_REQUIRED.
- **coincidência de método:** ShantiDraconis/millennium-riemann-classical `(commit d3dc123, documentação)`, `—`: peso Λ(n)/n para amostrar funções na escala logarítmica. Commit d3dc1234 (2025-12-12T22:26:55Z); commit registrado como copilot-swe-agent[bot].
- **coincidência de método:** ShantiDraconis/M-Core `atk-kernel/ATK/ZeroClasses/ExplicitaLimite.lean`, `formula_explicita`: Σ_{|γ| ≤ T_k} m_ρ x^ρ/ρ → x − ψ(N) − log 2π − ½ log(1 − x^(−2)), sem hipóteses. Commit e46f9417 (2026-10-27T12:00:42Z); PR #144 criado 2026-10-27T08:00:31Z.
- **coincidência de método:** ShantiDraconis/M-Core `atk-kernel/ATK/ZeroClasses/ChebyshevSuave.lean`, `Ssm, Ssm_eq_integral`: S(x) = Σ_{n ≤ x} Λ(n)(1 − n/x), com inversão de Mellin. Commit c8f12c7 (2026-10-27T03:31:04Z); PR #126 criado 2026-10-27T03:31:07Z.
- **resultado parcial:** ShantiDraconis/M-Core `atk-kernel/ATK/ZeroClasses/VonKoch.lean`, `RH_of_psi`: |ψ(N) − N| ≪ N^θ ⇒ ζ ≠ 0 em Re s > θ. Commit f1d516f7 (2026-10-27T03:56:12Z); PR #128 criado 2026-10-27T03:56:29Z.
- **resultado parcial:** ShantiDraconis/M-Core `atk-kernel/ATK/ZeroClasses/Unilateral.lean`, `semZeros_of_psi_le, rh_iff_psi_le`: ψ(N) − N ≤ A(N + 1)^θ + K ⇒ ζ(s) ≠ 0 em Re s > θ; RH ↔ ∀ ε > 0, ψ(N) − N ≤ A(N + 1)^(1/2 + ε) + K. Commit b7f16721 (2026-10-27T11:47:02Z); PR #160 criado 2026-10-27T11:47:06Z.
- **resultado parcial:** ShantiDraconis/M-Core `atk-kernel/ATK/ZeroClasses/PiUnilateral.lean`, `semZeros_of_cimaTheta, semZeros_of_cimaPi, rh_iff_pi_le`: um lado de θ(x) − x ou de π(x) − Li(x) com expoente θ ∈ [1/2, 1) ⇒ ζ ≠ 0 em Re s > θ. Commit 33278824 (2026-10-27T15:22:40Z); PR #170 criado 2026-10-27T15:22:44Z.
- **coincidência de método:** ShantiDraconis/atk-riemann-public `research/branch-inventory-and-ramp/RampAlgebra.lean (cópia no M-Core: atk-kernel/ATK/ZeroClasses/RampaChebyshev.lean)`, `ramp_term, ramp_weighted_sum`: R(x) = Σ Λ(n)(x/n − 1) = S(x) + 2x ∫₁ˣ S(t)/t² dt (parte algébrica em Lean; integral em texto). Commit bf27d015 (2026-11-21T13:33:42Z); registro público de 21/11; ainda sem compilação do kernel, por isso fica em coincidência de método até o kernel aceitar RampaChebyshev.
- **Falta para a identidade:** compilar a identidade da rampa (RampaChebyshev); somar sobre n ≡ 1 mod q com o peso 1 − χ_d(n); critério para todos os caracteres mod q; teorema Lean ligando semZeros_of_psi_le ao critério deles

### LX-GRH-04: A cota de um lado em si, com expoente −1/2 + ε (a parte com a força de RH)

- **Rota externa:** `grh/src/New/Reduction/OneSidedBound.lean`, `New.eventually_primeRemainder_le_rpow` (72fead1, 2026-11-25).
- **Nível:** coincidência de método. **Obrigação própria:** OPEN_MATH.
- **coincidência de método:** ShantiDraconis/M-Core `atk-kernel/ATK/ZeroClasses/Unilateral.lean`, `semZeros_of_psi_le, rh_iff_psi_le`: ψ(N) − N ≤ A(N + 1)^θ + K ⇒ ζ(s) ≠ 0 em Re s > θ; RH ↔ ∀ ε > 0, ψ(N) − N ≤ A(N + 1)^(1/2 + ε) + K. Commit b7f16721 (2026-10-27T11:47:02Z); PR #160 criado 2026-10-27T11:47:06Z.
- **Falta para a identidade:** a própria cota; no M-Core ela é equivalente a RH (rh_iff_psi_le) e segue OPEN_MATH

### LX-GRH-05: Redução do resto em x ao resto total dos dados mais o teorema dos números primos num ponto muito maior

- **Rota externa:** `grh/src/New/Reduction/OneSidedBound.lean`, `New.Data.primeRemainder_le` (72fead1, 2026-11-25).
- **Nível:** sem peça. **Obrigação própria:** PARAMETER_UNRESOLVED.
- **Falta para a identidade:** não há peça sua; precisa de enunciado e prova do zero

### LX-GRH-06: Existência de dados admissíveis em escalas x ≪ x₁ ≪ b para todo x grande

- **Rota externa:** `grh/src/New/Reduction/Data/Existence.lean`, `New.eventually_exists_data` (72fead1, 2026-11-25).
- **Nível:** sem peça. **Obrigação própria:** WITNESS_REQUIRED.
- **Falta para a identidade:** não há peça sua; precisa de enunciado e prova do zero

### LX-GRH-07: Desigualdade principal: tamanho contra divisibilidade de um determinante de formas

- **Rota externa:** `grh/src/New/Reduction/MainInequality.lean`, `New.star_inequality` (72fead1, 2026-11-25).
- **Nível:** sem peça. **Obrigação própria:** PARAMETER_UNRESOLVED.
- **Falta para a identidade:** não há peça sua; precisa de enunciado e prova do zero

### LX-GRH-08: Teorema A: formas curtas geram (cota de tamanho e de índice)

- **Rota externa:** `grh/src/New/Reduction/ShortAndEnough.lean`, `New.Data.span_short_integralRamified_eq_top, New.Data.indexLe_normalizedPoincare` (72fead1, 2026-11-25).
- **Nível:** sem peça. **Obrigação própria:** PARAMETER_UNRESOLVED.
- **Falta para a identidade:** não há peça sua; precisa de enunciado e prova do zero

### LX-GRH-09: Teorema B: formas suficientes (segundo momento)

- **Rota externa:** `grh/src/New/Reduction/ShortAndEnough.lean`, `New.Data.enough_forms` (72fead1, 2026-11-25).
- **Nível:** sem peça. **Obrigação própria:** PARAMETER_UNRESOLVED.
- **Falta para a identidade:** não há peça sua; precisa de enunciado e prova do zero

### LX-GRH-10: Teorema C: formas integrais são longas (cota inferior do determinante)

- **Rota externa:** `grh/src/New/Determinant/Twist/LongForms.lean`, `New.Data.integral_forms_long` (72fead1, 2026-11-25).
- **Nível:** sem peça. **Obrigação própria:** PARAMETER_UNRESOLVED.
- **Falta para a identidade:** não há peça sua; precisa de enunciado e prova do zero

## Onde procurei

- git log --all -G em 24 repositórios clonados com todos os refs (12 públicos e 12 privados ligados a RH) e nos 614 branches do M-Core, em *.lean, *.md, *.tex, *.py, inclusive arquivos apagados.
- **Repositórios:** M-Core (614 branches), m-core-riemann, clay-riemann-proof, clay-riemann-statement, atk-riemann-public, atk-math-core-public, -m-core-mathematical-core, mvei-formal-public, lean-uniform-bounds, lean-refinement-bridge, atk-certified-priority-record, Elyon-Public-Proof, millennium-attack, M-private, Riemann-energy-proofline, millennium-riemann-I, millennium-riemann-classical, emergent-identity-rh, Riemann-multistate-program, Riemann-unity-zero, riemann-indeterminacy, zeta-i-formal.lean, lc-rh-coercivity, open-math-scoped-final, critical-bridge-formalization-private.
- **LX-GRH-05 a 10:** só de nome: as ocorrências mais antigas são citações (Bombieri 2000, Bombieri–Lagarias, 'símbolos de Landau', 'segundo momento' de ζ, 'Bost' só em notas de comparação). Nenhum determinante, levantamento theta, série de Poincaré, dado admissível ou desigualdade de tamanho contra divisibilidade.
- **Não lidos:** Figshare 10.6084/m9.figshare.33990856 (o acesso a api.figshare.com está bloqueado nesta sessão); os demais ~180 repositórios ShantiDraconis sem RH no nome (cobertos só pela busca de código no branch padrão).
- **Registros anteriores ligados:** atk-riemann-public d581d16 e c9eeb65 (21/11/2026); atk-riemann-public 2026-11-22-priority-evidence-comparison; M-Core 3500c69f docs/FINAL_ROOT_PROVENANCE_025.md (15/12/2026).


Datas do M-Core são as do commit que criou o arquivo, ancestral do main. O horário de cada PR vem da API do GitHub; commits sem PR ficam só com a data do commit.
