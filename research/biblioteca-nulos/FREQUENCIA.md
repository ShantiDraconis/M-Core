# Frequência

[Índice](README.md)

## Frequência dos comportamentos executados

Base: 8 nulos computacionais. Conta quantos respondem **sim**.

| Comportamento | sim | de |
|---|---|---|
| x é falso | 5 | 8 |
| x + 1 absorve | 4 | 7 |
| x * 0 absorve | 4 | 7 |
| x == x | 4 | 8 |

## Frequência no código Lean do M-Core

672 arquivos `.lean` do `main` (`58a00a0`), sem comentários nem strings. Contagem textual, do mais ao menos frequente.
Inclui arquivos fora do `atk-kernel` e históricos, que o auditor não certifica.

| Construção | ocorrências |
|---|---|
| `Real.log` (candidato a 0^{log}) | 3352 |
| `∫` (candidato a 0^{∫}) | 1681 |
| `Real.sqrt` / `√` (candidato a 0^{√}) | 900 |
| `none` | 492 |
| `𝓝 0` (NULL) | 278 |
| `⨅` / `sInf` (candidato a 0^{sInf}) | 118 |
| `𝓝[>]` (NULL^+) | 102 |
| `𝓝[≠]` (NULL^±) | 53 |
| `𝓝[<]` (NULL^-) | 18 |
| `=o[` / `=O[` (taxas) | 11 |
| linha `axiom` | 4 |
| `sorry` | 2 |
| `admit` | 0 |

Arquivos com `sorry` ou `axiom`: `Contaminated/NotImported/atk-kernel-experimentos/AxiomaHipotetico.lean`, `audit/testes_portao/casos/C02.lean`.
