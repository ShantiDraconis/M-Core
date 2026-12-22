# Valores-lixo nas definições das obrigações

[Índice](README.md)

Pergunta: alguma obrigação pode ficar verdadeira por causa de um zero de convenção?
Leitura do código do `main` (`58a00a0`); nada foi recompilado aqui.

| Definição | Operador com valor-lixo | Proteção encontrada |
|---|---|---|
| `residualSq` (RH) | `∫` | `ATK.RiemannFaithful.integrable_residual`: integrável para todo `N, c` |
| `rho k t = fract(1/(k·t))` (RH) | divisão | usado com índice `k+1` e `t` em `(0, ∞)` |
| `DN N = ⨅ c, residualSq N c` (RH) | `⨅` em ℝ | índice não vazio e valores ≥ 0 por construção (integral de quadrado) |
| `UniformLogBound` | divisão por `log(N+2)` | `N+2 ≥ 2`, logo `log > 0` |
| `ExclusaoResidualDescida` (Beal) | nenhum | usa só `^`, `+`, `gcd`, divisibilidade |
| NS, PNP, Hodge, BSD, YM (paramétricas) | depende do modelo | auditar cada modelo genuíno; L3, L4, L5 ainda não existem |

Nas definições de RH e Beal lidas não encontrei zero de convenção que torne a obrigação trivial.
Falta auditar os modelos genuínos de NS e P vs NP e as definições internas dos módulos.
