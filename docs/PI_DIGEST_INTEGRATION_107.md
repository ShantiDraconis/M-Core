# Integração pi-digest-audit-107 no M-Core

Fonte: `ShantiDraconis/pi-border-primes`, ramo `pi-digest-audit-107`, cabeça `8e4154b`, 71 arquivos (49 relatórios, 22 formais), mais as 15 transcrições de pesquisa de 2026-12-15.
Ledger (dados completos, SHA de cada arquivo, estados calculados): `docs/FINAL_ROOT_PI_DIGEST_INTEGRATION_107.json`.
Índice mestre: chave `pi_digest_integration_107` em `docs/FINAL_ROOT_RECOVERY_INDEX.json`.

## Onde cada resultado ficou

| Campo | Destino |
|---|---|
| Dados extraídos | `records[].data` do ledger (arquivo, commit, blob, métricas recalculadas) e `storage` (snapshot do D1 `sd-scientific-index`) |
| Produtor | `records[].producer` / `transcript_catalog.entries[].producer`, com a definição Lean quando existe |
| Testemunha | declarações `witness*`, `pi_Z*`, `pi_trunc*`, `orbit_*` em `atk-kernel/ATK/PiDigest` |
| Lei | `records[].law` (enunciado e alcance) |
| Teorema candidato | 19 módulos em `atk-kernel/ATK/PiDigest`, 100 declarações em `atk-kernel/gate/candidates.txt` |
| Obrigações | `records[].obligations` com o campo da fila residual e `formal_implication: false` |
| Habitante / certificação | `state` calculado: `Unresolved` até haver certificado do portão; `kernel.certified = 0` |
| Índice | chave `pi_digest_integration_107`; `shanti-os/indexes/SD_PI_HISTORICAL_RECOVERY.json` → `piDigestAudit107` |

## Lean

* 13 módulos portados do pi-border-primes (namespace `ATK.PiDigest.*`), com as correções registradas no cabeçalho de cada arquivo:
  `matches` é palavra reservada no Lean 4.35 (renomeado `matchCount`); `div_lt_div_right` não existe na Mathlib fixada;
  provas com `simp [Nat.add_mod]` e `simp [..., ← delta]` trocadas por provas sem risco de laço.
* `TailProducers.segment_divisibility` é vazia (`0 = 0` em `ZMod 3` e `ZMod 19`) e não é contada como testemunha.
* 6 módulos novos, escritos a partir das transcrições:
  * `TruncationTailDynamics`: `Pₙ₊₁ = 10Pₙ + dₙ₊₁`, `fract(10ᵏx) = fract(10ᵏ fract x)`, `0 ≤ dₙ₊₁ ≤ 9`, `0 ≤ x − Tₙ < 10⁻ⁿ`.
  * `PiTruncationCertified`: `⌊10⁵π⌋ = 314159` e `⌊10²⁰π⌋ = 314159265358979323846` a partir das cotas da Mathlib; Z03 (159), Z04 (141) e a primeira cópia de Z06 (592) como enunciados sobre π.
  * `ReconvergenceTheory`: energia circular 46, distância 14, energia 0 sob complemento, média uniforme 85/10, invariância por composição, órbita de 89709.
  * `ModularReconvergence`: `∃ n, r + nc ≡ 0 (mod 10) ⇔ gcd(c,10) ∣ r`.
  * `ThirdDifferenceBound`: `|Δ³| ≤ 36`; `Δ³ ≡ 0 (mod m) ⇒ Δ³ = 0` para `m ≥ 37`, falso para `m = 36`.
  * `ZeroOneModels`: em `ℝ/ℤ` vale `1 = 0`; num semianel `0 = 1` torna tudo 0; com `(0:ℕ) = 1` como hipótese prova-se `RH ∧ ¬RH`.
* Nomes de lemas conferidos nos fontes da Mathlib `56a00585` e do Lean `v4.35.0`; os portes e os módulos novos ainda não rodaram no pino atual do `atk-kernel`.
* Evidência de kernel em outro pino: no ramo `universal-lake-build` (`94824ee`, alvo Lake `PiResearch`, Lean v4.19, Railway `51bd0e86`, marcador `EXISTING_AXIOM_AUDIT_PASS`) passaram os 59 enunciados dos 11 módulos portados que estão nesse alvo, só com `propext`, `Classical.choice`, `Quot.sound` (58 sem contar a declaração vazia). Os enunciados são os mesmos daqui; mudaram só provas. O ledger registra cada um em `external_kernel_evidence` e marca 10 registros como `LogicalTruth@lean-v4.19`.
* Sobreposição com o ramo: `PiSymmetry.third_bound` ≈ `third_diff_bound`; `PiExactLinkage.reconstruction`/`digit_range`/`truncation_interval` ≈ `prefix_extension`/`next_digit_range`/`trunc_error`; `PiIntervalLinkage.prefix_sandwich` é o método por trás de `pi_trunc5`/`pi_trunc20` (as instâncias para π estão só aqui). Detalhes em `cross_references`.

## Conferência das transcrições

* Recalculadas e corretas: posições Z01–Z06 (com dígitos exatos de π), órbita de 89709, distâncias 9 044 182 / 9 044 187, χ² = 4,7254 das frequências, viés da informação mútua, tamanhos de tensor, tempos de espera, identidade `|e^{iTₙ}+1| = 2 sin(Rₙ/2) ≤ Rₙ`.
* Não reproduzido: "energia direta 70" de 012345/987654 (circular 46, quadrados simples 166, mod 10 246).
* Enunciado corrigido: "para qualquer módulo" na anulação de Δ³ vale só para `m ≥ 37`.
* Não encontrados em nenhuma fonte: produtores HALF01–HALF10 e "32 simetrias".
* 213 itens catalogados: 69 com teorema candidato, 18 só numéricos, 115 só especificação, 9 problemas abertos, 2 sem fonte.

## Evidência numérica

Todas as contagens ficam dentro do esperado sob dígitos iid: z ingênuo da curvatura nula 0,19, compensação 0,25, ABAB 1,78; holdout de ordem 3 com perda logarítmica acima da uniforme; 89709 com P(X ≥ 6 | λ = 3,11) ≈ 0,095. Nenhum teste rejeita o modelo uniforme.

## Rotas de confronto com RH

E1 (Forcar.lean), zero de Davenport–Heilbronn, Lagarias até 10⁷, teoremas de Robin/Lagarias, autovalores de Weil e o protocolo de refutação: proveniência verificada por blob; nenhuma fornece testemunha contra RH.

## Efeito no fechamento

Campos da fila residual alterados: 0. Certificados no pino atual: 0; em Lean v4.19: 59. `FINAL_ROOT` inalterado. Uma hipótese `0 = 1` prova qualquer enunciado e a sua negação, e o portão rejeita axiomas além de `propext`, `Classical.choice` e `Quot.sound`; por isso nenhum fechamento é derivado dela.

## Pendências

1. Rodar o portão em `GATE_MODE=candidates` (Railway) para os 100 candidatos no pino atual; os 42 que ainda não passaram em pino nenhum são os 6 módulos novos, `PiStructuralAlgebra` e `PositionalPatternDynamics`.
2. TR02b: `0 < π − Tₙ` via `irrational_pi`; P09: `Rₙ → 0`; P10/TR09: não periodicidade da expansão decimal.
3. Executar a validação pré-registrada da regra GUR `PQ₁ → C(P)Q₂Q₁` sobre os blocos v9 novos do D1.
4. TR08/TR10 (normalidade de π) permanecem problemas abertos da matemática.
