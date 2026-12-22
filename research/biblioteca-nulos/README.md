# Biblioteca de nulos, zeros e indeterminados

56 tipos específicos e 80 famílias. Classe: **ferramenta** (matemática e comportamentos conhecidos).
Não resolve nenhuma obrigação: `FINAL_ROOT` continua `null`.

- [Frequência dos comportamentos](FREQUENCIA.md)
- [Auditoria de valores-lixo nas obrigações](AUDITORIA.md)
- [`Lib.lean`](Lib.lean) (não compilado)
- Regenerar: `python3 gerar.py . <repo>`

## Tipos

### A. Zeros por modo de aproximação

| Tipo | Definição |
|---|---|
| [NULL^0 (zero exato)](tipos/zero-exato.md) | filtro principal `pure 0`: a quantidade é igual a 0. |
| [NULL (tende a zero)](tipos/null-vizinhanca.md) | `Tendsto f l (𝓝 0)`. |
| [NULL^+](tipos/null-mais.md) | `𝓝[>] (0:ℝ)`: aproximação por valores positivos. |
| [NULL^-](tipos/null-menos.md) | `𝓝[<] (0:ℝ)`: aproximação por valores negativos. |
| [NULL^± (nunca zero)](tipos/null-furado.md) | `𝓝[≠] (0:ℝ)`: tende a zero sem atingi-lo. |
| [NULL^ℂ](tipos/null-complexo.md) | `𝓝[≠] (0:ℂ)`. |
| [NULL^θ (direção fixa)](tipos/null-raio.md) | imagem de `NULL^+` por `r ↦ r·e^{iθ}`. |
| [NULL^osc](tipos/null-oscilatorio.md) | sequência como `(−1)ⁿ/n`: tende a 0 trocando de sinal. |
| [NULL^ε](tipos/null-infinitesimal.md) | `Hyperreal.epsilon`: positivo e menor que todo real positivo. |
| [NULL^{1/log}](tipos/null-taxa-log.md) | `O(1/log N)`. |
| [NULL^{α}](tipos/null-taxa-potencia.md) | `O(N^{-α})`, `α > 0`. |
| [NULL^{exp}](tipos/null-taxa-exp.md) | `O(e^{-cN})`, `c > 0`. |

### B. Indeterminações e polos

| Tipo | Definição |
|---|---|
| [I^{0/0}](tipos/ind-0-sobre-0.md) | forma-limite `0/0`: os limites das partes não determinam o limite do todo. |
| [I^{∞/∞}](tipos/ind-inf-sobre-inf.md) | forma-limite `∞/∞`: os limites das partes não determinam o limite do todo. |
| [I^{0·∞}](tipos/ind-0-vezes-inf.md) | forma-limite `0·∞`: os limites das partes não determinam o limite do todo. |
| [I^{∞−∞}](tipos/ind-inf-menos-inf.md) | forma-limite `∞−∞`: os limites das partes não determinam o limite do todo. |
| [I^{0^0}](tipos/ind-0-elev-0.md) | forma-limite `0⁰`: os limites das partes não determinam o limite do todo. |
| [I^{1^∞}](tipos/ind-1-elev-inf.md) | forma-limite `1^∞`: os limites das partes não determinam o limite do todo. |
| [I^{∞^0}](tipos/ind-inf-elev-0.md) | forma-limite `∞⁰`: os limites das partes não determinam o limite do todo. |
| [I^{polo}](tipos/polo.md) | `a/x`, `a ≠ 0`, `x → 0`. |

### C. Zeros por convenção no Lean (valores-lixo)

| Tipo | Definição |
|---|---|
| [0^{div}](tipos/lean-div-zero.md) | `(a : ℝ) / 0 = 0` por convenção, porque as funções em Lean são totais. |
| [0^{log}](tipos/lean-log-zero.md) | `Real.log 0 = 0` por convenção, porque as funções em Lean são totais. |
| [0^{√}](tipos/lean-raiz-negativa.md) | `Real.sqrt (-1) = 0` por convenção, porque as funções em Lean são totais. |
| [0^{sInf}](tipos/lean-sinf-vazio.md) | `sInf (∅ : Set ℝ) = 0` por convenção, porque as funções em Lean são totais. |
| [0^{ℕ−}](tipos/lean-nat-sub.md) | `(2 : ℕ) - 3 = 0` por convenção, porque as funções em Lean são totais. |
| [0^{∫}](tipos/lean-integral.md) | `∫ f (f não integrável) = 0` por convenção, porque as funções em Lean são totais. |

### D. Nulos computacionais (executados)

| Tipo | Definição |
|---|---|
| [None (Python)](tipos/py-none.md) | o valor `None (Python)` do ambiente de execução. |
| [NaN (Python)](tipos/py-nan.md) | o valor `NaN (Python)` do ambiente de execução. |
| [NULL (SQL)](tipos/sql-null.md) | o valor `NULL (SQL)` do ambiente de execução. |
| [null (JS)](tipos/js-null.md) | o valor `null (JS)` do ambiente de execução. |
| [undefined (JS)](tipos/js-undefined.md) | o valor `undefined (JS)` do ambiente de execução. |
| [NaN (JS)](tipos/js-nan.md) | o valor `NaN (JS)` do ambiente de execução. |
| [NaN (C)](tipos/c-nan.md) | o valor `NaN (C)` do ambiente de execução. |
| [NULL (C)](tipos/c-null.md) | o valor `NULL (C)` do ambiente de execução. |
| [+0.0](tipos/zero-ieee-mais.md) | zero IEEE 754 com sinal positivo. |
| [-0.0](tipos/zero-ieee-menos.md) | zero IEEE 754 com sinal negativo. |
| [0^{underflow}](tipos/subfluxo.md) | resultado não nulo arredondado para zero. |
| [Unknown (Kleene)](tipos/desconhecido.md) | terceiro valor lógico; F=0, I=½, V=1. |
| [⊥ (não terminação)](tipos/nao-terminacao.md) | `Part.none`: computação sem valor. |

### E. Obrigações de prova (sorry^X)

| Tipo | Definição |
|---|---|
| [sorry^O1m](tipos/sorry-O1m.md) | obrigação: `Tendsto DN atTop (𝓝 0)` (equivale a RH). |
| [sorry^O2](tipos/sorry-O2.md) | obrigação: `ExclusaoResidualDescida` (equivale a Beal). |
| [sorry^O3](tipos/sorry-O3.md) | obrigação: cota a priori da enstrofia. |
| [sorry^O4](tipos/sorry-O4.md) | obrigação: `SAT ∉ P`. |
| [sorry^O5](tipos/sorry-O5.md) | obrigação: classes de Hodge algébricas em codimensão média. |
| [sorry^O6](tipos/sorry-O6.md) | obrigação: posto = posto analítico quando ≥ 2. |
| [sorry^O7](tipos/sorry-O7.md) | obrigação: fórmula refinada de BSD. |
| [sorry^O8](tipos/sorry-O8.md) | obrigação: construção 4D com axiomas OS e clustering `m > 0`. |
| [sorry^L3](tipos/sorry-L3.md) | obrigação: modelo genuíno de Hodge. |
| [sorry^L4](tipos/sorry-L4.md) | obrigação: modelo genuíno de BSD. |
| [sorry^L5](tipos/sorry-L5.md) | obrigação: modelo genuíno de Yang–Mills. |
| [sorry^B2](tipos/sorry-B2.md) | obrigação: `FermatLastTheorem` (só necessária na rota com pontes). |
| [sorry^B5](tipos/sorry-B5.md) | obrigação: casos conhecidos de Hodge. |
| [sorry^B6](tipos/sorry-B6.md) | obrigação: Gross–Zagier–Kolyvagin. |
| [sorry^B7](tipos/sorry-B7.md) | obrigação: reconstrução de Osterwalder–Schrader. |
| [sorry^B8](tipos/sorry-B8.md) | obrigação: Darmon–Merel. |
| [sorry^tail](tipos/sorry-tail.md) | estimativa de cauda da soma de Báez-Duarte. |

## Nulos computacionais lado a lado

| Valor | x == x | x + 1 absorve | x * 0 absorve | x é falso |
|---|---|---|---|---|
| [None (Python)](tipos/py-none.md) | sim | erro | erro | sim |
| [NaN (Python)](tipos/py-nan.md) | não | sim | sim | não |
| [NULL (SQL)](tipos/sql-null.md) | indefinido | sim | sim | indefinido |
| [null (JS)](tipos/js-null.md) | sim | não | não | sim |
| [undefined (JS)](tipos/js-undefined.md) | sim | não | não | sim |
| [NaN (JS)](tipos/js-nan.md) | não | sim | sim | sim |
| [NaN (C)](tipos/c-nan.md) | não | sim | sim | não |
| [NULL (C)](tipos/c-null.md) | sim | n/a | n/a | sim |

## 80 famílias

| ID | Família | Natureza | Tipos ligados |
|---|---|---|---|
| 01 | [NULL](familias/f01-null.md) | Ausência | 3 |
| 02 | [None](familias/f02-none.md) | Não atribuição | 1 |
| 03 | [NaN](familias/f03-nan.md) | Invalidade numérica | 3 |
| 04 | [Undefined](familias/f04-undefined.md) | Indefinição | 1 |
| 05 | [Sorry](familias/f05-sorry.md) | Incompletude demonstrativa | 2 |
| 06 | [Admit](familias/f06-admit.md) | Admissão | 0 |
| 07 | [Oops](familias/f07-oops.md) | Abandono demonstrativo | 0 |
| 08 | [Zero](familias/f08-zero.md) | Anulação | 6 |
| 09 | [Infinity](familias/f09-infinity.md) | Infinitude | 2 |
| 10 | [Indeterminate](familias/f10-indeterminate.md) | Indeterminação | 6 |
| 11 | [Error](familias/f11-error.md) | Erro | 0 |
| 12 | [Unknown](familias/f12-unknown.md) | Desconhecimento | 1 |
| 13 | [Bottom](familias/f13-bottom.md) | Estado inferior ou divergência computacional | 1 |
| 14 | [Singular](familias/f14-singular.md) | Singularidade | 1 |
| 15 | [Empty](familias/f15-empty.md) | Vazio | 0 |
| 16 | [Missing](familias/f16-missing.md) | Informação faltante | 0 |
| 17 | [Void](familias/f17-void.md) | Ausência de resultado | 0 |
| 18 | [Unit](familias/f18-unit.md) | Tipo com um único elemento | 0 |
| 19 | [False](familias/f19-false.md) | Falsidade | 0 |
| 20 | [True](familias/f20-true.md) | Verdade | 0 |
| 21 | [Contradiction](familias/f21-contradiction.md) | Contradição | 0 |
| 22 | [Undecidable](familias/f22-undecidable.md) | Indecidibilidade | 0 |
| 23 | [Unprovable](familias/f23-unprovable.md) | Não demonstrabilidade relativa a um sistema | 0 |
| 24 | [Independent](familias/f24-independent.md) | Independência axiomática | 0 |
| 25 | [Axiom](familias/f25-axiom.md) | Premissa axiomática | 0 |
| 26 | [Postulate](familias/f26-postulate.md) | Postulado | 0 |
| 27 | [Conjecture](familias/f27-conjecture.md) | Conjectura | 0 |
| 28 | [Hypothesis](familias/f28-hypothesis.md) | Hipótese | 0 |
| 29 | [Open](familias/f29-open.md) | Problema aberto | 0 |
| 30 | [Pending](familias/f30-pending.md) | Estado pendente | 0 |
| 31 | [Partial](familias/f31-partial.md) | Definição parcial | 0 |
| 32 | [Incomplete](familias/f32-incomplete.md) | Incompletude | 0 |
| 33 | [Inconsistent](familias/f33-inconsistent.md) | Inconsistência | 0 |
| 34 | [Impossible](familias/f34-impossible.md) | Impossibilidade | 0 |
| 35 | [Unreachable](familias/f35-unreachable.md) | Estado inalcançável | 0 |
| 36 | [Divergent](familias/f36-divergent.md) | Divergência | 0 |
| 37 | [Convergent](familias/f37-convergent.md) | Convergência | 1 |
| 38 | [Oscillatory](familias/f38-oscillatory.md) | Oscilação | 1 |
| 39 | [Infinitesimal](familias/f39-infinitesimal.md) | Infinitesimalidade | 1 |
| 40 | [Transfinite](familias/f40-transfinite.md) | Transfinitude | 0 |
| 41 | [Overflow](familias/f41-overflow.md) | Excesso de representação | 0 |
| 42 | [Underflow](familias/f42-underflow.md) | Subfluxo numérico | 1 |
| 43 | [Deadlock](familias/f43-deadlock.md) | Impasse computacional | 0 |
| 44 | [Livelock](familias/f44-livelock.md) | Atividade sem progresso | 0 |
| 45 | [Timeout](familias/f45-timeout.md) | Limite temporal excedido | 0 |
| 46 | [Exception](familias/f46-exception.md) | Exceção | 0 |
| 47 | [Uninitialized](familias/f47-uninitialized.md) | Estado não inicializado | 0 |
| 48 | [NotImplemented](familias/f48-notimplemented.md) | Operação não implementada | 0 |
| 49 | [NotApplicable](familias/f49-notapplicable.md) | Inaplicabilidade | 0 |
| 50 | [NaT](familias/f50-nat.md) | Ausência de valor temporal | 0 |
| 51 | [Censored](familias/f51-censored.md) | Informação censurada | 0 |
| 52 | [Redacted](familias/f52-redacted.md) | Informação ocultada | 0 |
| 53 | [Ambiguous](familias/f53-ambiguous.md) | Ambiguidade | 0 |
| 54 | [Uncertain](familias/f54-uncertain.md) | Incerteza | 0 |
| 55 | [Approximate](familias/f55-approximate.md) | Aproximação | 0 |
| 56 | [Exact](familias/f56-exact.md) | Exatidão | 0 |
| 57 | [Residual](familias/f57-residual.md) | Resíduo | 0 |
| 58 | [Remainder](familias/f58-remainder.md) | Resto | 0 |
| 59 | [Boundary](familias/f59-boundary.md) | Fronteira | 0 |
| 60 | [Limit](familias/f60-limit.md) | Limite | 1 |
| 61 | [Discontinuous](familias/f61-discontinuous.md) | Descontinuidade | 0 |
| 62 | [Degenerate](familias/f62-degenerate.md) | Degeneração | 0 |
| 63 | [Nilpotent](familias/f63-nilpotent.md) | Nilpotência | 0 |
| 64 | [Idempotent](familias/f64-idempotent.md) | Idempotência | 0 |
| 65 | [Absorbing](familias/f65-absorbing.md) | Absorção | 0 |
| 66 | [Identity](familias/f66-identity.md) | Identidade | 0 |
| 67 | [Kernel](familias/f67-kernel.md) | Núcleo | 0 |
| 68 | [Vacuum](familias/f68-vacuum.md) | Vácuo físico | 0 |
| 69 | [GroundState](familias/f69-groundstate.md) | Estado fundamental | 0 |
| 70 | [Superposition](familias/f70-superposition.md) | Superposição | 0 |
| 71 | [Collapse](familias/f71-collapse.md) | Colapso ou redução | 0 |
| 72 | [Entangled](familias/f72-entangled.md) | Emaranhamento | 0 |
| 73 | [Horizon](familias/f73-horizon.md) | Horizonte | 0 |
| 74 | [Critical](familias/f74-critical.md) | Estado crítico | 0 |
| 75 | [Bifurcation](familias/f75-bifurcation.md) | Bifurcação | 0 |
| 76 | [Attractor](familias/f76-attractor.md) | Atrator | 0 |
| 77 | [Repeller](familias/f77-repeller.md) | Repulsor | 0 |
| 78 | [Chaotic](familias/f78-chaotic.md) | Dinâmica caótica | 0 |
| 79 | [Top](familias/f79-top.md) | Elemento superior | 0 |
| 80 | [FixedPoint](familias/f80-fixedpoint.md) | Ponto fixo | 0 |
