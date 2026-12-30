# Inventário de declarações Lean (30/12/2026)

O número de fundamentos não é fixado de antemão. Ele sai da extração de todas as definições, leis,
teoremas, operadores e estruturas dos repositórios, com duplicatas removidas.

## Escopo desta passada

- **Branch `main`** de 6 repositórios: `M-Core`, `-m-core-mathematical-core`, `clay-riemann-proof`, `m-core-riemann`, `horizon-prime---framework` e `pi-border-primes`.
- **Fora:** o M-Private e os outros ~45 repositórios varridos pelo censo do Railway, que não estão nesta sessão, e as outras branches do M-Core.
- **Método:** extração sintática, sem elaborador Lean. Duplicata = mesmo tipo de declaração com o mesmo enunciado normalizado (espaços colapsados, comentários removidos). Equivalências semânticas não textuais não são detectadas.
- **Reprodução:** `python3 -I atk-kernel/mcnf/inventario_declaracoes_20261230.py <pasta com os clones> <saida.json>`.

## Números

| medida | valor |
|---|---|
| arquivos `.lean` | 4.500 |
| declarações brutas | 78.352 |
| distintas por enunciado (todas as origens) | 59.910 |
| porte externo `openai/NavierStokesAndEuler` (`atk-kernel/NavierStokes/`) | 29.595 distintas |
| cópias (`kernelaudit/`, `recuperado/`, `imports/`) | 6.032 distintas |
| **próprias, sem o porte da OpenAI** | **26.784 distintas** |

As 26.784 próprias se dividem assim:

| categoria | distintas |
|---|---|
| teoremas | 20.996 |
| definições (`def`, `abbrev`, `opaque`) | 4.174 |
| estruturas (`structure`, `class`, `inductive`) | 1.434 |
| axiomas declarados | 150 |
| instâncias | 30 |

**Candidatos a fundamento.** São as definições, estruturas e axiomas distintos cujo texto não cita nenhum outro nome definido no projeto, só core ou Mathlib. Pelo critério sintático, há 458 em todas as origens. A independência real exige o grafo de dependências elaborado pelo Lean (`Environment` com as constantes de cada declaração), que é o próximo passo quando houver build.

**Axiomas.**
- No M-Core, os axiomas próprios são arneses de teste deliberados: `FakeInhabitantHarness`, `C05` (`2 + 2 = 5`) e `AxiomaHipotetico`.
- No `horizon-prime---framework` há 36 axiomas em arquivos de prova (`HorizonPrime`, `Gaps`, `FinalTheorem_BSD.lean`). Tudo o que depende deles é condicional.

**Marcadores:** 398 `sorry`, 3 `admit`, 33 `native_decide`, em todas as origens.

Arquivos:
- `INVENTARIO_MAIN.json`: resumo, amostras, axiomas e enunciados mais repetidos.
- `DECLARACOES_MAIN.json`: uma linha por declaração, com repositório, arquivo, tipo, nome e hash do enunciado.
