# Parâmetros exatos e travas corrigidas (29/12/2026)

Delta: 0. Nenhuma folha fecha.

## Travas corrigidas
- **Pino 4.35 local:** cadeia inteira compilada aqui, sem custo, 0 falhas. Os 5 módulos do oráculo (#413, #414, #416 e este PR) passam no replay do kernel e no `#print axioms` (144 teoremas, só axiomas padrão).
- **polyrith:** nenhum goal residual é identidade polinomial, então `linear_combination` não tem alvo.

## Parâmetros preenchidos, cada um com o termo
- Beal: bases até 50 e expoentes 3..7, 56 triplos residuais (`chkR_correto`, `beal_ate50_x_y_z`).
- RH: largura `1/(256·A T)` em altura `T` (`zAte_regiao`).
- Funcionais de coexistência com `R = 0 ⟺ folha`: `R_RH`, `R_Beal`, `R_BSD₁`, `R_NS`; lacuna de YM pelo `spectrum`.
- Objetos que refutam: `ZeroFora` (RH) e `SolResidual` (Beal).

## Hodge e YM
`modeloHodge` e `modeloYM` usam o que a Mathlib tem (esquemas sobre ℂ, lisura, propriedade, ciclos algébricos; grupo compacto, Hilbert, espectro). O resto fica como dados nomeados: 6 em Hodge e 6 em YM. F_H e F_Y continuam PARAMETER_UNRESOLVED.

## O que continua sem valor
Os 164 parâmetros de taxa do atlas (p, q, c, limites…): provar que existem já implica o problema.
