# Linha de pesquisa: parâmetros como incógnitas (30/12/2026)

> **Nota de atualização (30/12/2026, auditoria de fidelidade).** Este relatório foi escrito tratando os
> sete problemas como abertos. Isso está desatualizado em dois pontos:
> - **RH**: há prova formal externa aceita pelo kernel do Lean (Alpöge/Claude, 20/11/2026; repositório
>   `lsernau/grh-lean`; Lean FRO e Mathlib Initiative declararam "full confidence"; o Clay ainda não
>   decidiu prêmio). O M-Core já a herda em `ATK.Terminal.RH` (`terminal : RiemannHypothesis`), com
>   estatuto de herança externa. Os cálculos daqui (zeros, Li, D_N) seguem válidos como instâncias.
> - **Navier–Stokes**: a OpenAI publicou prova em Lean das alternativas (C) e (D) do Clay (explosão com
>   força); o M-Core a herda em `ATK.NSFechamentoC.navierStokes`. A alternativa (A), regularidade global
>   sem força, que é a folha `nsO3`/`NSReal` do FINAL_ROOT, continua aberta.
> Ver `registro/AUDITORIA_FIDELIDADE_20261230.md`.


Ideia: cada parâmetro vira incógnita; não se sabe o valor, só que existe e satisfaz alguma relação; derivar e integrar até extrair o valor (real, fracionário, imaginário).

Condição para o método funcionar: a incógnita precisa estar presa a uma equação conhecida (ζ(ρ)=0, L(E,s), Navier–Stokes, equação do grupo de renormalização). Derivada e integral extraem informação dessa equação; sem equação não há o que extrair.

## 0. O que os "parâmetros" do M-Core são hoje

`universal/atlas_parametros_convergencia_v1_5.json` tem, para cada problema, os mesmos 27 ou 28 termos: `p, q, c, integral, limit` (positivo e negativo), `x±, B, C, D, H, A, R, L±, λ±`. Eles vêm de um único modelo de taxa, copiado nos 7 problemas:

- λ(t) = c / (t^p (log t)^q)
- resíduo = exp(−∫λ)
- zero ⇔ p<1, ou p=1 e q≤1

O atlas já traz a fórmula de recuperação por derivadas (`parameter_recovery_exact_family`):

- A = −tλ'/λ
- p = A + t log t·A'
- q = −t(log t)²A'

Só RH tem um resíduo definido para alimentar esse modelo: D_N de Báez-Duarte. Nos outros seis, o próprio atlas registra "faithful residual not established", e por isso todos os 164 termos ficam PARAMETER_UNRESOLVED. Para esses seis, abaixo vai a equação em que a incógnita real do problema vive, com o cálculo feito.

## 1. RH: os zeros ρ = β + iγ como incógnitas (`rh_zeros.py`)

- **Integração (Delves–Lyness).** s_k = (1/2πi)∮(s−c)^k ζ'/ζ ds = Σ(ρ−c)^k.
  - Contornos: σ∈[−0.5, 1.5], com bordas nos pontos de Gram (θ(g_n)=nπ, sem usar zeros).
  - s_0 conta os zeros; pelas identidades de Newton, s_1…s_k dão um polinômio cujas raízes são os zeros.
- **Resultado:** 28 zeros com 9.67 < γ < 97.71, todos recuperados só por integração.
  - |β − 1/2| < 10⁻¹⁶ (β = 1/2, valor fracionário).
  - Erro em γ: 5·10⁻¹⁴ contra `mpmath.zetazero`.
  - γ: 14.1347251417347, 21.0220396387716, 25.0108575801457, …, 95.8706342282453.
- **Contagem independente na reta crítica (trocas de sinal de Z(t)):** 28 = 28. Logo, nessa faixa, todo zero tem β = 1/2.
- **Derivação (Li).** λ_n = 1/(n−1)!·dⁿ/dsⁿ[s^{n−1} log ξ(s)] em s=1, calculado pela integral de Cauchy.
  - λ₁ = 0.023095708966121, λ₂ = 0.0923457352280467, …, λ₂₀ = 8.76927687209322.
  - Todos são positivos (RH ⇔ λ_n ≥ 0 para todo n).
- **Limite:** isto é verificação até uma altura finita. RH fala de infinitos zeros e não decorre de nenhum cálculo finito.

## 2. RH: o modelo p, q, c do próprio atlas (`rh_baez_duarte.py`)

- **Montagem do resíduo:**
  - D_N = 1 − bᵀG⁻¹b
  - b_k = (log k + 1 − γ)/k
  - G pela fórmula de Vasyunin, conferida contra integração direta: diferença ≤ 2·10⁻⁹ em (1,2), (2,3), (1,5), (3,7).
- **Precisão:** 80 dígitos; a diferença para o cálculo com 50 dígitos é 3·10⁻⁴⁹. D_1 = 0.8582120513955109, igual ao atlas.

| N | D_N | D_N·log N |
|---|---|---|
| 10 | 0.023771865556 | 0.054737 |
| 50 | 0.011869048866 | 0.046432 |
| 100 | 0.010188762502 | 0.046921 |
| 200 | 0.008920725383 | 0.047265 |
| 300 | 0.007994899431 | 0.045601 |
| 400 | 0.007707773754 | 0.046181 |

- **O que RH prevê:**
  - D_N log N → C₀ = 2 + γ − log 4π = 0.0461914179.
  - Essa é a cota inferior de Burnol, e a assintótica conjecturada por Báez-Duarte–Balazard–Landreau–Saias.
  - Então −log D = log log N + K, logo λ(t) = 1/(t log t). No modelo do atlas isso dá **p = 1, q = 1, c = 1**.
- **Valores medidos:**
  - Em N = 400, D_N log N = 0.046181. C₀ = 0.046191.
  - Com p fixo em 1, ajustando a forma integrada (suave):
    - q = 1.058 ± 0.029, c = 1.19 ± 0.05 (N de 10 a 400);
    - q = 1.27 ± 0.23 (N de 100 a 400).
  - Ajuste livre de (p, q, c): matriz com condicionamento 1.4·10⁴ e saída sem sentido (p = −133). p e q não se separam numa janela finita.
- **Conclusão:** o ponto que RH prevê, (p, q) = (1, 1), fica exatamente na fronteira da classificação do atlas (`q_critical_at_p1 = 1`).
  - q = 1 dá resíduo → 0 (RH). Qualquer q > 1 dá resíduo positivo.
  - Nenhum conjunto finito de dados distingue q = 1 de q = 1 + ε. Por isso esta rota não pode fechar O1m por cálculo: precisa de prova do limite.

## 3. BSD: o posto e o termo líder (`bsd_rank.py`)

Derivei L(E,s) em s = 1 até a primeira derivada não nula. As outras incógnitas também saem por cálculo:

- w, pelo teste theta (integral);
- Ω, por ∫dx/(2y + a₁x + a₃) sobre E(ℝ);
- Reg, por lim h(2ⁿP)/4ⁿ;
- #Ш, isolado na fórmula de BSD.

| curva | w | r (derivadas) | L⁽ʳ⁾(1)/r! | Ω | #Ш analítico |
|---|---|---|---|---|---|
| 11a1 | +1 | 0 | 0.253841860855911 | 1.26920930427955 | 1.0 (c₁₁ = 5, T = 5) |
| 37a1 | −1 | 1 | 0.305999773834052 | 5.98691729246392 | 1.000000002 (Reg = 0.05111140815) |
| 389a1 | +1 | 2 | 0.759316500288427 | 4.98042512171011 | — (precisa de 2 geradores) |
| 5077a1 | −1 | 3 | 1.731849900119300 | 4.15168798308693 | — |

Que o posto analítico seja igual ao posto algébrico está provado só para r ≤ 1 (Gross–Zagier + Kolyvagin). As curvas 389a1 e 5077a1 caem exatamente na parte aberta de BSD.

## 4. Navier–Stokes (`ns_ym.py`)

- **Escala.** Pus u_λ = λᵃu(λx, λᶜt) e exigi o mesmo expoente em todos os termos. Resultado:
  - a = 1, c = 2, pressão 2;
  - s_c = 1/2 (Ḣ^{1/2}, fracionário), q_c = 3 (L³);
  - Prodi–Serrin: 2/p + 3/q = 1;
  - Leray auto-similar: α = β = 1/2.
- **Ponto central:** a energia escala como λ⁻¹, ou seja, é supercrítica. É por isso que a regularidade global não sai da energia.
- **Problema inverso:** ν escondida (0.0137) e recuperada de E(t) de Taylor–Green.
  - Por d log E/dt: 0.0137 (erro 10⁻¹⁵).
  - Por dE/dt = −ν∫ω²: 0.013702 (erro 10⁻⁴).

## 5. Yang–Mills (`ns_ym.py`)

- **Grupo de renormalização integrado:**
  - b₀ = 11N/(48π²), b₁ = 17N²/(384π⁴);
  - Λ = μ·exp(−24π²/(11 N g²)), com correção de dois laços (b₀g²)^(−51/121);
  - μ·dΛ/dμ = 0, confirmado simbolicamente.
- **Por que derivar não acha o gap:** Δ = κΛ, e todas as derivadas de exp(−1/g²) em g = 0 são 0 (ordens 0 a 6, simbólico). Nenhuma ordem de derivação em g enxerga o gap, e κ só sai de rede, numericamente.
- **Rede 2D SU(2) (solúvel):** σ escondida e recuperada pela derivada de −log W(A).
  - Monte Carlo: 0.8308. Exato, −log(I₂/I₁) em β = 2: 0.8367 (0.7 %).
  - Em 4D contínuo, isso é justamente o que falta construir.

## 6. P vs NP, Hodge, Beal (`pnp_hodge_beal.py`)

- **P vs NP:**
  - DPLL em 3-SAT aleatório (razão 4.26), n de 20 a 80: T ~ 2^{0.064 n}, medido pela derivada de log₂T em n.
  - Esse número mede um algoritmo. P vs NP é sobre todos os algoritmos e não se decide por medição.
- **Hodge:**
  - h^{p,q} extraídos como coeficientes da série ((1−t^{d−1})/(1−t))^{n+2}:
    - K3: 1/20/1;
    - quíntica em P³: 4/45/4;
    - quártica em P⁴: h^{2,1} = 30;
    - quíntica de Calabi–Yau: h^{2,1} = 101;
    - cúbica em P⁵: 1/21/1.
  - Todos conferem com a característica de Euler.
  - A conjectura pergunta se as classes racionais (p,p) são algébricas. Isso não é um valor numérico a derivar.
- **Beal:**
  - Na caixa A, B ≤ 150 e x, y de 3 a 8: 153 soluções, todas com mdc > 1, e 0 coprimas.
  - Invariante χ = 1/x + 1/y + 1/z − 1: só (3,3,3) dá χ = 0; o resto dá χ < 0, e então Darmon–Granville garante finitude por assinatura, não ausência de solução.

## Síntese

| problema | incógnita real | valor extraído | o que decide o problema |
|---|---|---|---|
| RH | β dos zeros; (p, q, c) do atlas | β = 1/2 em 28 zeros; λ₁…λ₂₀ > 0; (p, q, c) ≈ (1, 1, 1) | todos os zeros / limite exato de D_N log N |
| BSD | r, Ш | r = 0, 1, 2, 3; Ш = 1 | posto analítico = posto algébrico para r ≥ 2 |
| NS | expoentes de escala | s_c = 1/2, q_c = 3, energia λ⁻¹ | estimativa crítica global |
| YM | Λ, Δ = κΛ | Λ(g) fechado; κ invisível a derivadas | construção 4D + gap |
| PNP | expoente c | 0.064 (este algoritmo) | cota inferior para todo algoritmo |
| Hodge | h^{p,q} | exatos | algebricidade das classes |
| Beal | A, B, C, x, y, z | 0 soluções coprimas na caixa | ausência para todo tamanho |

Reproduzir: `python3 <script>.py results/<nome>.json`. Precisa de mpmath, numpy, scipy e sympy. O tempo total fica em torno de 5 minutos.
