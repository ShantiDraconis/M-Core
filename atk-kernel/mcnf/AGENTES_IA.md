# Executores de IA do Shanti Draconis

O diretor (`shanti_director.mjs`) monta os pacotes de trabalho do time; até aqui nenhum agente os executava
(`BLOCKED_NO_MATHEMATICAL_WORKER`). Estes arquivos ligam os executores:

| arquivo | papel |
|---|---|
| `worker_ia.mjs` | executor: lê um pacote JSON no stdin, chama o modelo de IA e devolve JSON no stdout |
| `verificar_lean.mjs` | verificador: compila no kernel do Lean todo código devolvido e recusa sorry, axiomas novos e erros |
| `continuous_runner.mjs` | ciclo: plano → próximos pacotes → executores → kernel, com teto de gasto |
| `run_agentes.sh` + `Dockerfile.agentes` | serviço do Railway (Lean 4.35.0 + Mathlib do atk-kernel + Node) |

## Variáveis do serviço

| variável | padrão | para quê |
|---|---|---|
| `MCORE_PROVIDER` | `anthropic` | `anthropic`, `openai` (ou qualquer endpoint compatível via `OPENAI_BASE_URL`) |
| `MCORE_MODEL` | `claude-sonnet-5-5` | modelo; obrigatório para `openai` |
| `ANTHROPIC_API_KEY` / `OPENAI_API_KEY` | — | chave do provedor, posta **pelo dono da conta** no painel do Railway |
| `MCORE_MAX_JOBS` | 5 | pacotes por ciclo (teto de gasto) |
| `MCORE_CYCLE_SECONDS` | 21600 | intervalo entre ciclos (6 h) |
| `MCORE_MAX_CYCLES` | 0 | ciclos por deploy (0 = sem limite) |
| `MCORE_MAX_TOKENS` | 6000 | tokens de saída por pacote |
| `MCORE_VERIFY` | 1 | compila o código devolvido no kernel |

Teto por dia com os padrões: 4 ciclos × 5 pacotes = 20 chamadas, cada uma com no máximo 6000 tokens de saída.
A fila gira: cada ciclo pega os próximos pacotes, então as 136 tarefas em fila passam todas em cerca de 7 dias.

## Estados

- `worker_failed`: o executor não respondeu (chave ausente, erro HTTP, tempo esgotado).
- `SEM_LEAN`: a resposta não trouxe código (por exemplo, `inferencia_aberta` com a primeira lacuna).
- `RECUSADO_FONTE`: o código tem `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` ou `unsafe`.
- `KERNEL_FALHOU`: não compilou, ou usa axioma fora de propext, Classical.choice e Quot.sound.
- `KERNEL_OK`: compilou no kernel local. **Não é certificado**: nenhuma bandeira terminal muda, e o resultado
  só entra no repositório depois de revisão e do portão `universal_green.py`.

Tudo fica em `$MCORE_STATE_DIR/cycle-N/` (`<job>.json`, `lean/<job>.lean`, `verificacao.json`) e o resumo
de cada ciclo sai no log como `SHANTI_AGENTES_CICLO {...}`.

## Teste local sem custo

```sh
MCORE_STATE_DIR=/tmp/agentes MCORE_WORKER=$PWD/atk-kernel/mcnf/worker_ia.mjs MCORE_PROVIDER=mock \
MCORE_MAX_JOBS=3 MCORE_MAX_CYCLES=1 MCORE_VERIFY=1 MCORE_LEAN_CMD=lean node atk-kernel/mcnf/continuous_runner.mjs
```
