# Obrigações e parâmetros do ATK/M-Core

Estado em 08/12/2026, sobre o commit `58a00a0`: `FINAL_ROOT = null`, 0 de 7 linhas verdes.
Nada nesta pasta resolve algum dos sete problemas.

## Critério de linha verde

Teorema sem hipóteses, só com `propext`, `Classical.choice` e `Quot.sound`, sem `sorry`, cujo
tipo seja o enunciado oficial. Nas linhas paramétricas, a ligação (L1–L5) também fechada.

## Obrigações por linha

| Linha | Ligação | Ponte | Produtor | Enunciado do produtor |
|---|---|---|---|---|
| RH | não exige | B1 provada | O1m | `D_N → 0` (equivale a RH) |
| Beal | não exige | nenhuma na rota direta; B2 e B8 na outra | O2 | `ExclusaoResidualDescida` |
| NS | L1 fechada | B3 provada | O3 | cota da enstrofia em `[0,T)` para todo dado admissível suave até `T` |
| P vs NP | L2 fechada | B4 provada | O4 | `SAT ∉ P` |
| Hodge | L3 falta | B5 falta | O5 | classe de Hodge é algébrica para `2 ≤ p ≤ dim X − 2` |
| BSD | L4 parcial | B6 falta | O6, O7 | posto = posto analítico se ≥ 2; fórmula refinada |
| Yang–Mills | L5 falta | B7 falta | O8 | para todo `G` compacto simples, medida OS com clustering `m > 0` |

## Parâmetros livres

Os campos dos modelos de Hodge, BSD e Yang–Mills não têm definição genuína completa. Enquanto
isso, o enunciado paramétrico pode ser verdadeiro ou falso por escolha
(`DependenciaModelo.lean`; para NS e P vs NP, `ATK/FinalRoot.lean`).

| Modelo | Campos |
|---|---|
| Hodge (L3) | `Variety`, `SmoothProjective`, `dim`, `Class`, `IsHodge`, `IsAlgebraic` |
| BSD (L4) | `Curve`, `rank`, `analyticRank`, `RefinedFormula` |
| Yang–Mills (L5) | `Group`, `CompactSimple`, `Euclidean`, `OSAxioms`, `ClusterRate`, `Quantum`, `reconstruct`, `IsQuantumYM`, `GapAtLeast` |

## Condições que um argumento não pode pular

- RH: a taxa `K/log(N+2)` é mais forte que RH; o alvo mínimo é `D_N → 0`.
- NS: `y' = −a·y + b·y³` explode se `b·y₀² > a`; a desigualdade sozinha não basta.
- NS: a rota `S ≤ θνz + C·y²` está refutada no projeto.
- Yang–Mills: no modelo de rede, `m(β) → 0` no acoplamento fraco; falta uniformidade.
- BSD: a ponte B6 só cobre posto analítico ≤ 1.
- P vs NP: a cota explícita disponível no projeto é linear.
- Beal: todas as condições residuais sobre `(x,y,z)` precisam ser cobertas.

## Registro divergente em Beal

`obligations.json` usa `GCDLowerBoundSmallExponents`; `terminal_gates.json` usa
`ExclusaoResidualFinal` (com B2 e B8); `Beal.lean.tpl` usa `ExclusaoResidualDescida` (sem pontes).

## Fases

0. Compilar o `atk-kernel` e gerar `reports/report.json`.
1. RH: compilar [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (`72fead1`, Lean 4.35.0),
   portar o kernel, escrever `ATK/Terminal/RH.lean`, rodar o auditor. Ainda não executado.
2. Pontes publicadas (B5–B8, B2), preferindo formalizações externas.
3. Ligações L4, L3, L5, com teorema de fidelidade e revisão contra o enunciado do Clay.
4. Produtores abertos O2–O8: pesquisa sem rota conhecida e sem prazo.
