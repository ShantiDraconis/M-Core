# Regra do Shanti Draconis: rotas sem conclusão e extensões numéricas

Para cada rota aberta, o diretor tenta os conjuntos e extensões aplicáveis e registra, para cada um:
`ι : A → B`, o lema de transferência e o que foi provado em `B`. Sem os três, a rota continua aberta
(`mcnf/TransferenciaClosure.lean`). Uma rota sem hipóteses só fecha quando compila e passa no auditor.

| Linha | Conjunto ou extensão | Veredito |
|---|---|---|
| Beal | `ZMod m` | não exclui: `(1,0,1)` é solução. Com bases invertíveis, exclui casos particulares, sob essa condição |
| Beal | `ℝ`, `ℂ` | não exclui: sempre existe `c` |
| RH | classes de nulos / grandezas por ordem | registram a ordem de `D_N`; não fornecem a cota que falta |
| RH | hiper-reais | `D_N → 0` vira "`D_H` infinitesimal para todo `H` infinito": reformulação |
| NS, PNP, Hodge, BSD, YM | — | nenhum lema de transferência registrado |

A tabela é argumento escrito, não resultado do kernel.
