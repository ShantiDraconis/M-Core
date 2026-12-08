# NotProved^failed^dependenciasProvadas

## Arquivo
atk-kernel/mcnf/proof_catalog/notproved--failed--dependenciasprovadas.md

## Definição
dependencies proved: not satisfied in audit record. coordinate only; not a theorem proof.

## Domínio
One of the 14 named audit coordinates, for a fixed statement and proof artifact. Coordinate values in Fin 3. Layer: mathematics.

## Direção
Evidence satisfaction order 0 ≤ 1 ≤ 2. Changes require a justified observation; revision can lower a recorded value.

## Limites
Exact coordinate value 0; deficit 2. Limit under eventual satisfaction is 2; no convergence is presumed.

## Operações
| a | b | meet | envelope |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 0 | 1 | 0 | 1 |
| 0 | 2 | 0 | 2 |
| 1 | 0 | 0 | 1 |
| 1 | 1 | 1 | 1 |
| 1 | 2 | 1 | 2 |
| 2 | 0 | 0 | 2 |
| 2 | 1 | 1 | 2 |
| 2 | 2 | 2 | 2 |

The envelope is not a proof-composition rule. All required dependency audit coordinates may be combined conservatively by meet only under a shared criterion policy.

## Condições de existência
A named requirement and a recorded observation with provenance. Satisfaction requires evidence for that exact requirement.

## Relações
- [NotProved^unknown^dependenciasProvadas](notproved--unknown--dependenciasprovadas.md)
- [Proved^dependenciasProvadas](proved--dependenciasprovadas.md)

## Frequência
Not measured for this new alias. No occurrence count is asserted.

## Status Lean
Specification linked to [ProvadoClasse.lean](../ProvadoClasse.lean); source not compiled in this session. Finite coordinate semantics.

## Ligação M-Core
[Registry](../proof_families.json) · [model and constraints](../PROOF_FAMILIES.md) · [terminal targets](../../scripts/terminal_gates.json). No gate promoted by this specification.

Total de campos exibidos: 11.
