# Certificado intervalar de D_N (Báez-Duarte), N = 1…200

Família do kernel (`ATK.Conditional.Riemann.DN`): `ρ_k(t) = {1/(kt)}`, `k = 1…N`, `χ = 1_(0,1]`, em **L²(0,∞)**.
`D_N = 1 − bᵀG⁻¹b`, `G_jk = ∫₀^∞ {t/j}{t/k} dt/t²`, `b_k = (log k + 1 − γ)/k`, `‖χ‖² = 1`.

## Método (rigoroso, aritmética intervalar `mpmath.iv`, 90 dígitos)
- `G_jk` (mdc = g): `G_jk = G_{j/g,k/g}/g`. Para coprimos, `L = jk`: integração exata por peças em `[0, 16L]`
  (parte racional + `(1/jk) Σ_p C_p log p` com `C_p` inteiro + `Σ n_t/t`), e cauda `[16L, ∞)` por período com a
  expansão de Taylor de `1/t²` até ordem 44, momentos exatos, `ζ(s, 16,5)` de Hurwitz por Euler–Maclaurin e resto
  explícito. Teste: `G₁₁ = log 2π − γ` confere em 50 dígitos.
- Cota superior: `D_N ≤ Q(c) = 1 − 2b·c + cᵀGc` para `c` da solução em 180 dígitos.
- Cota inferior: `D_N = Q(c) − rᵀG⁻¹r ≥ Q(c) − ‖r‖²·‖G_N⁻¹‖`, `r = Gc − b`; por entrelaçamento de Cauchy
  `‖G_N⁻¹‖ ≤ ‖G_200⁻¹‖ ≤ ‖X‖_F/(1 − ‖I − G_200 X‖_F) ≤ 148 775,6`.
- Largura de todos os intervalos de `D_N`: < 10⁻⁸⁵ (margem de arredondamento decimal incluída em `analisa.py`).
- Reproduzir: `python3 -I verify.py 200 16 44 90 saida.json` (≈ 15 min) e `python3 -I analisa.py saida.json`.

## Valores certificados (truncados; intervalos completos em `DN_intervalos_N200.json`)
| N | D_N |
|---|---|
| 1 | 0,8582120513955108846699602 = 1 − (1−γ)²/(log 2π − γ) |
| 2 | 0,2899645737422027318112006 |
| 5 | 0,0361015998186054042030530 |
| 10 | 0,0237718655560395737496697 |
| 50 | 0,0118690488660955661103789 |
| 100 | 0,0101887625014779902486828 |
| 200 | 0,0089207253834699650725374 |

## a_N = 1 − D_{N+1}/D_N
- `a_N > 0` certificado para todo `N = 1…199` (cada gerador novo baixa D_N estritamente).
- `N·log N·a_N` tem média ≈ 1 em cada bloco (2–25: 1,03; 50–100: 1,01; 150–200: 0,94), mas oscila muito:
  mínimos 1,33·10⁻⁴ (N = 75), 3,08·10⁻⁴ (111), 3,73·10⁻⁴ (145), 4,23·10⁻⁴ (78), 5,28·10⁻⁴ (190); máximo 7,63 (N = 95).
- Consequência: a hipótese pontual `a_N ≥ c/(N log N)` (lei `lei_NlogN`, aceita pelo kernel) só vale nesta faixa
  com `c ≤ 1,3·10⁻⁴`. A forma em média (Σ em blocos) é a que os dados sustentam. Obrigação concreta: PROOF_REQUIRED.

## Ordem no infinito
- Kernel (`ATK.Sistemas.LimiteRH`, compilado): `D_∞ = inf D_N` existe, `st(D_H) = D_∞` para todo hiperinteiro
  infinito `H`, e `D_∞ ≤ D_N`. Daqui: `0 ≤ D_∞ ≤ 0,0089207253834699650725…` (a cota numérica vem deste certificado,
  não do kernel).
- Alvo conjectural (não é fato): `D_N ~ C_RH/log N`, `C_RH = 2 + γ − log 4π = 0,0461914179322421…`. Medido:
  `D_N·log N / C_RH` = 1,0052 (N = 50), 1,0158 (100), 1,0182 (150), 1,0232 (200).

## Região excluída pelo piso
Um zero `ρ = σ + iτ`, `1/2 < σ < 1`, força `piso(ρ) ≤ D_∞ ≤ D_200⁺`, `1/D_200⁺ = 112,098507354…`.
- Piso de energia do PR #429 (`energyFloor`, compilado naquele ramo): `|ρ|²·(1/(2σ−1) + 1/(1−σ)²) ≥ 112,0985`.
  O mínimo de `K(σ)` é em `σ* = 1/φ = 0,6180339887…` (raiz de `(1−σ)³ = (2σ−1)²`), `K(σ*) = φ⁵ = 11,0901699…`.
  Logo não há zero fora da linha com `|ρ| < 3,1792949`; por σ: 0,6 → 3,157; 0,75 → 2,496; 0,9 → 1,052.
- Piso `m(ρ)²` de `main` (`ForaDaLinha.piso_DN`): raio máximo 2,2702573 em `σ = 0,6319…`.
- Essa região é pequena: só exclui zeros de módulo < 3,18. Não fecha O1.

## Normalização: D₁ = 0,858…, não 0,314…
O registro `research/exact-tail-parameters-20261229.json` (PR #456, origem ChatGPT) usa o domínio `(0,1]`,
`G'_11 = log 2π − γ − 1` e `D'_1 = 1 − (1−γ)²/(log 2π − γ − 1) = 0,31425…`. Esse é o problema restrito a L²(0,1),
sem o termo de cauda `(Σ c_k/k)²` de `(1,∞)`. Vale `D'_N ≤ D_N`, e `D'_N → 0` não está ligado a RH no kernel.
O `D_N` do kernel (critério provado em `BaezDuarteBridge`) é o de L²(0,∞): `G_11 = log 2π − γ`, `D_1 = 0,85821…`.
O modelo geométrico `29/N²` desse registro é ilustração, não parâmetro de Riemann.
