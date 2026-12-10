# Port do ATK para Lean 4.35.0 — certificado da compilação completa

Rodada 113b · classe: **ferramenta** (manutenção do port; nenhum enunciado novo de problema).

| Item | Valor |
|---|---|
| Toolchain | `leanprover/lean4:v4.35.0` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` (a mesma do grh-lean) |
| grh-lean | `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (`subDir = "grh"`) |
| Módulos do ATK compilados | 503/503 (`lake build`, 0 erros), incluindo MCNFFalta e MCNFParameterRecovery do main 43000a9c |
| Arquivos auditados (diretórios do workflow) | 448/448 OK |
| Teoremas esperados certificados | 8920/8920, só `propext`, `Classical.choice`, `Quot.sound` |
| Fontes com `sorry`/`admit`/`axiom` | 0 |
| `sources_sha256` | `c75d7fe8e09f44724aac59b06b3d538784a088637086f12096b729cb49d14498` (T2 congelado) |
| `ATK.HerancaRH` | 19/19 teoremas com os 3 axiomas padrão; 98 equivalências instanciadas por `#check` |
| `universal_green.py` | Riemann ✅ PROVADA; `LINES_GREEN 1/7`, `BRIDGES_IN_KERNEL 3/6`, `UNIVERSAL_GREEN false`, `FINAL_ROOT null` |

## Correções que o port exigiu

| Arquivo | Causa | Correção |
|---|---|---|
| `ATK/PostoLivre.lean` | a Mathlib separou `HasUniqueDiv` de `IsAddTorsionFree`; `Module.Free ℤ` passa por `IsTorsionFree ℤ ← HasUniqueDiv` | `have : HasUniqueDiv M` a partir de `IsAddTorsionFree M` (grupo comutativo); enunciado inalterado |
| `ATK/FltRegular/NumberTheory/Hilbert92.lean` | a mesma separação; `rank_quotient_eq_of_le_torsion` saiu do fecho de imports | `local instance : HasUniqueDiv G`; `import Mathlib.LinearAlgebra.Dimension.Torsion.Basic` |
| `ATK/FltRegular/…/CyclRat.lean`, `MoreLemmas.lean`, `KummersLemma/Field.lean`, `CaseII/InductionStep.lean` | lemas de raízes primitivas movidos para `Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits` | import desse módulo |
| `ATK/ZeroClasses/BDPisoExato.lean` | `positivity` com metavariável na reescrita de `arg` (ordem de elaboração nova) | `Complex.ofReal_natCast` e `Complex.natCast_arg` |
| `ATK/HerancaRH.lean` | a lista de equivalências incluía `fecha_O1`, que é implicação (`RotaO1 → RH`), não `↔` | removida; `rotaO1_iff_rh` continua na lista (98) |

## Método

`lake build ATK ATK.HerancaRH` e os 10 módulos fora do fecho de `ATK.lean`. Os `#print axioms` vêm da
elaboração do próprio build (logs reproduzidos pelo Lake), separados por arquivo no formato do workflow e lidos por
`scripts/check_axioms.py` e `scripts/universal_green.py`. O CI continua sendo a autoridade; as Actions do repositório
estão paradas por cobrança, então este é o certificado local.
