# Peças que faltam em cada portão (lidas de `terminal-templates/*.lean.tpl`)

O instalador (`scripts/instalar_portao.py`) recusa qualquer portão com `PROVA_*`/`LIGACAO_*`
restantes, `sorry`/`admit`/`axiom`, falha de compilação, axiomas fora do padrão ou tipo diferente
do enunciado oficial. Este arquivo só lista os espaços vazios. Nada foi compilado.

| Portão | Espaços vazios | Já existe termo no kernel? |
|---|---|---|
| RH | `PROVA_DO_PRODUTOR` (`D_N → 0`) | não (equivale a RH) |
| Beal | `PROVA_DO_PRODUTOR` | não |
| NS | `PROVA_DA_PONTE_B3`, `PROVA_DO_PRODUTOR_O3` | B3: **sim**, `ATK.ObligationsClosed.B3`; O3: não |
| P vs NP | `PROVA_DA_PONTE_B4`, `PROVA_DO_PRODUTOR_O4` | B4: **sim**, `ATK.ObligationsClosed.B4`; O4: não |
| Hodge | `PROVA_DA_PONTE_B5`, `PROVA_DO_PRODUTOR_O5`, `LIGACAO_L3` | nenhum (B5 não formalizada) |
| BSD / BSDClay / BSDRefinada | `PROVA_DA_PONTE_B6`, `PROVA_DO_PRODUTOR_O6`, `PROVA_DO_PRODUTOR_O7`, `LIGACAO_L4` | nenhum (B6 não formalizada) |
| YM | `PROVA_DA_PONTE_B7`, `PROVA_DO_PRODUTOR_O8`, `LIGACAO_L5` | nenhum (B7 não formalizada) |
| `*Refutacao` (7) | `PROVA_DA_REFUTACAO` | não |
| PNPModelo, NSModelo, BSD, VerdeFiel, ClosedMathGate | nenhum (sem espaços) | instaláveis se compilarem |

Parciais preparados (ponte preenchida, produtor ainda vazio — NÃO instaláveis):
`portoes_parciais/NS.lean.parcial` e `portoes_parciais/PNP.lean.parcial`.
Resta em cada um exatamente um espaço: o produtor (`O3`, `O4`).
