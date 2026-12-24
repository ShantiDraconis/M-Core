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

Cada pacote vai para um provedor, em rodízio pela ordem do pacote na fila. Só entram no rodízio os provedores cuja
credencial está configurada; os demais da lista são pulados até a credencial existir.

| variável | padrão | para quê |
|---|---|---|
| `MCORE_PROVIDERS` | `anthropic` | lista: `claude-code`, `anthropic`, `openai`, `compat` (ex.: `claude-code` ou `anthropic,openai,compat`) |
| `CLAUDE_CODE_OAUTH_TOKEN`, `CLAUDE_CODE_MODEL` | — | Claude Code com o token da **assinatura** do Claude, gerado uma vez com `claude setup-token`; sem chave de API |
| `MCORE_JOB_TIMEOUT_MS`, `MCORE_TIMEOUT_MS` | 120000, 110000 | tempo por pacote no diretor e no executor (para `claude-code`, 600000 e 590000) |
| `ANTHROPIC_API_KEY`, `ANTHROPIC_MODEL` | modelo `claude-sonnet-5-5` | Claude |
| `OPENAI_API_KEY`, `OPENAI_MODEL` | modelo obrigatório | OpenAI |
| `COMPAT_API_KEY`, `COMPAT_BASE_URL`, `COMPAT_MODEL` | os três obrigatórios | outro endpoint compatível com a API da OpenAI |
| `MCORE_MAX_JOBS` | 5 | pacotes por ciclo (teto de gasto) |
| `MCORE_CYCLE_SECONDS` | 21600 | intervalo entre ciclos (6 h) |
| `MCORE_MAX_CYCLES` | 0 | ciclos por deploy (0 = sem limite; 1 = ciclo de teste) |
| `MCORE_GITHUB_TOKEN_REGISTRO` | — | token do GitHub com escrita só no M-Core (Contents: Read and write); cada ciclo publica relatório e arquivos em `registro/agentes/ciclo-NNN/` na branch `railway/agentes-ciclos` |
| `MCORE_ORCAMENTO_USD` | — (obrigatório com provedor pago) | teto do gasto acumulado em tokens; sem ele nenhuma chamada paga sai |
| `MCORE_DESTRAVAR` | — | id da trava em `TRAVA_AGENTES.json`; libera os ciclos e força novo pré-voo |
| `MCORE_PRECO_ENTRADA_USD_MTOK`, `MCORE_PRECO_SAIDA_USD_MTOK` | tabela (Opus 5.6: 4 e 20) | preço por milhão de tokens, para modelo fora da tabela |
| `MCORE_CICLO_FINAL` | 0 | teto global persistente: nenhum ciclo de agentes passa do ciclo N do volume (0 = sem teto); diretor, censo e lotes continuam rodando |
| `MCORE_MAX_TOKENS` | 6000 | tokens de saída por pacote |
| `MCORE_VERIFY` | 1 | compila o código devolvido no kernel |

As chaves são postas no painel do Railway pelo dono da conta, nunca no código.

**Ciclo de teste:** `MCORE_PROVIDERS=anthropic,openai,compat`, `MCORE_MAX_JOBS=5`, `MCORE_MAX_CYCLES=1`: cinco pacotes
(Claude, OpenAI, compatível, Claude, OpenAI), uma vez, e o serviço para.

Com o ciclo contínuo nos padrões, o teto é de 4 ciclos × 5 pacotes = 20 chamadas por dia, cada uma com no máximo
6000 tokens de saída; a fila gira e passa pelas 136 tarefas em cerca de 7 dias.

## Orquestrador único

Com `MCORE_DIRETOR_INLINE=1`, cada execução do serviço faz, nesta ordem:
1. **Diretor** sobre todos os repositórios (`DIRECTOR_REPOS=all`), todas as branches e `DIRECTOR_DEPTH` commits de histórico;
   `MCORE_SEM_PROVA_EXTERNA=1` faz prova externa contar só como peça.
2. **Evidências** (`evidencias.py`): todo JSON de branch e histórico que cita uma obrigação, consolidado por obrigação
   (`diretor/evidencias.json`), com as lacunas; vai dentro de cada pacote dos agentes.
3. **Censo** (`MCORE_CENSO=1`): todo `.lean` distinto é extraído (`censo_extrair.py`) e `MCORE_CENSO_POR_CICLO` deles são
   compilados no kernel a cada execução (`censo.mjs`); o catálogo `censo/catalogo.json` acumula estado e V/F/C/N de cada
   arquivo e de cada teorema, até cobrir tudo.
4. **Convergência** (`convergencia.py`): `CLOSED_MATH` = ∧ das 7 linhas (lógico), média das peças (quantitativo) e peças
   que faltam (residual); `OPEN_MATH` = ¬`CLOSED_MATH`. Os dois só viram booleanos juntos e um é a negação do outro
   (teorema `open_closed_convergem` em Veritas.lean). Histórico em `convergencia.json`; divergência com o auditor = alerta.
5. **Lotes manuais** e **ciclo dos agentes** (prova e refutação de cada obrigação).

## Prova e refutação

Cada agente ataca a obrigação do pacote nos dois sentidos: tenta a prova e também a refutação (contraexemplo ou
derivação da negação). O verificador põe o que passa no kernel no lado pró (prova) ou contra (refutação/contraexemplo);
os dois lados juntos no mesmo modelo dão o estado coexistente, que é relatado como possível inconsistência.

## Lotes manuais

Respostas produzidas fora do ciclo (por exemplo, por Claude na conversa) ficam em
`atk-kernel/mcnf/trabalho/<lote>/<tarefa>.json`, no mesmo formato que o diretor grava. A cada deploy, `run_agentes.sh`
passa todos os lotes pelo kernel e publica `SHANTI_LOTE_MANUAL <lote> {...}` no log.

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
MCORE_STATE_DIR=/tmp/agentes MCORE_WORKER=$PWD/atk-kernel/mcnf/worker_ia.mjs MCORE_PROVIDERS=mock \
MCORE_MAX_JOBS=3 MCORE_MAX_CYCLES=1 MCORE_VERIFY=1 MCORE_LEAN_CMD=lean node atk-kernel/mcnf/continuous_runner.mjs
```

## Travas de custo

`travas_custo.mjs`, usado pelo executor e pelo laço:
- **Recusa ou saída vazia:** uma resposta com `stop_reason: "refusal"` ou 0 tokens de saída cria `TRAVA_AGENTES.json` (motivo, categoria, request id). Os pacotes seguintes não chamam o provedor, e as execuções agendadas pulam só a fase dos agentes (`SHANTI_AGENTES_TRAVADO`, depois `SHANTI_AGENTES_PAUSADO`) até `MCORE_DESTRAVAR` receber o id da trava. Nada aqui reescreve pacotes ou troca de modelo para passar por uma recusa.
- **Pré-voo:** depois de trocar chave, modelo, provedores ou executor, ou de destravar, o ciclo leva só 1 pacote (`SHANTI_AGENTES_PREVOO`). Os ciclos voltam a 5 pacotes só depois de uma resposta com saída.
- **Orçamento:** cada chamada paga grava tokens e custo estimado em `gasto/`. Antes de cada chamada, gasto acumulado + estimativa conservadora (entrada pelo tamanho do pacote e saída no teto `MCORE_MAX_TOKENS`) tem de caber em `MCORE_ORCAMENTO_USD`; se não couber, trava com motivo `orcamento`.
- **Relatório:** `RELATORIO.json` e `SHANTI_AGENTES_RELATORIO` trazem custo por pacote, custo do ciclo, gasto acumulado, orçamento, request id e a trava.

## Saúde de cada execução

Toda execução agendada termina com `saude.mjs`, que não chama nenhum modelo:
- imprime `SHANTI_SAUDE {...}` no log e grava `$MCORE_STATE_DIR/SAUDE.json`;
- com `MCORE_GITHUB_TOKEN_REGISTRO`, publica `registro/agentes/STATUS.json` na branch `railway/agentes-ciclos` (`[skip ci]`).

Campos: `diretor`, `censo` (ok, falhou, desligado), `kernel` (pronto, indisponivel, desligado), `rota_direta` (ok, falhou, sem_relatorio), `lotes` (lotes verificados nesta execução, KERNEL_OK sobre o total), `pos_processamento` (convergência, resolução, evidência FDE, registro), `agentes` (executado, pausado, falhou), `chamadas_api_nesta_execucao` (registros de gasto criados nesta execução; 0 quando pausado), `checkpoints` (runtime, convergência, catálogo do censo, evidências do diretor, resolução: data, se mudou nesta execução e se o JSON é válido), `pausa` (trava ou teto), `ciclo`, `teto`, `trava`, `gasto_acumulado_usd`, `orcamento_usd`, e a data do arquivo mais novo em `diretor/` e `censo/`. Se `gerado_em` tiver mais de 6 horas, a execução agendada não rodou.

Trava e teto pausam só a fase paga: diretor inline, rota direta, lotes, convergência, registro e censo rodam em toda execução.
