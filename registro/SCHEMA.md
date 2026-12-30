# Registro único de estados — esquema `mcore.registro.v1`

Um só lugar para o estado de cada obrigação do M-Core, para qualquer agente (Shanti Draconis, app, outra sessão)
retomar o trabalho sem depender da memória de quem parou. `GLOBAL_STATE.json`, `EVIDENCE_REGISTRY.json` e
`AGENT_TASK_QUEUE.json` são **gerados** por `atk-kernel/mcnf/registro_unico.py`; nada neles é digitado. Os demais
arquivos são registros de decisão e de histórico, mantidos à mão e versionados.

```
python3 -I atk-kernel/mcnf/registro_unico.py --composicao atk-kernel/mcnf/execucoes/<execução>.json \
    [--repos DIR_DE_CLONES_BARE] [--indice-publico -m-core-mathematical-core.git]
```

## Arquivos

| Arquivo | Conteúdo | Origem |
|---|---|---|
| `GLOBAL_STATE.json` | FINAL_ROOT, 7 linhas, 14 lacunas de `ClosedMathReal`, 26 obrigações | gerado |
| `EVIDENCE_REGISTRY.json` | resultado de kernel já gravado por teorema (arquivo, sha256 auditado × atual, axiomas) | gerado |
| `AGENT_TASK_QUEUE.json` | uma tarefa por obrigação não verificada: premissa aberta da melhor rota e alvo de refutação; responsável, ramo, checkpoint, dependências e evidências (DC-013) | gerado |
| `FAILED_ATTEMPTS.json` | rotas descartadas (falsos fechamentos, prova externa), para não repetir | à mão |
| `BLOCKERS.json` | impedimentos e quem destrava | à mão |
| `DECISION_REGISTRY.json` | decisões de método do dono do projeto | à mão |
| `AGENT_HANDOFF.json` | onde cada agente parou e o próximo passo | à mão / agentes |
| `PROVENANCE_RH.json` | rota do grh-lean (referência) → passo interno equivalente, com blob, commit e data | à mão, SHAs conferidos |
| `EIXOS.json` | 8 eixos de coexistência (7 linhas + Poincaré): camada clássica, camada de coexistência com refutação interna e classe numérica de refutação, ponto exato e critério de resolução | gerado por `atk-kernel/mcnf/eixos.py` |
| `ATRITO.json` | camada do atrito (eixo C, lote 003): tabelas dos operadores, leis, não trivialidade, atrito por obrigação e lemas candidatos | gerado por `atk-kernel/mcnf/atrito.py` |
| `RAILWAY_BUILDS_BRUTOS.json` | linhas `Built ATK.X` dos logs do Railway (30 dias), por implantação, serviço e commit | lido dos logs, sem edição |
| `RAILWAY_KERNEL_EVIDENCE.json` | por módulo: `COMPILADO_NO_KERNEL` quando o build vale para a fonte atual (pins, fonte e fecho de imports idênticos), e a lista do delta já compilada | gerado por `atk-kernel/mcnf/evidencia_railway.py` |
| `AUDITORIA_AXIOMAS.json` | por execução de auditoria: módulos, blob da fonte, teoremas e quantos usam axioma fora de {propext, Classical.choice, Quot.sound}; custo da execução | lido dos logs do Railway, sem edição dos números |

## Divisão entre motores e continuidade (DC-013, 24/12/2026)

Cada motor tem papel, prefixo de ramo e disponibilidade em `AGENT_HANDOFF.json#/motores` (mantido à mão, com data e
fonte). `registro_unico.py` lê isso e grava em cada tarefa de `AGENT_TASK_QUEUE.json` o responsável pela prova e pela
refutação, o ramo, o checkpoint (última entrada de `AGENT_HANDOFF.json#/entradas` com o id da tarefa), as dependências
(premissas abertas que são outras obrigações) e as evidências de kernel já gravadas. Motor fora de `DISPONIVEL` perde as
tarefas independentes para o próximo da ordem de substituição; as dependentes ficam retidas. Railway roda tudo o que
não usa IA externa; GitHub guarda o estado, mas não acorda uma sessão de IA no limite; só o kernel do Lean muda estado.

| Motor | Papel | Ramo | Situação registrada em 24/12 |
|---|---|---|---|
| ChatGPT | desenvolvimento matemático, operadores, integração | `chatgpt/` | não confirmado; entra colado pelo titular e só após compilar |
| Claude Duet | investigação independente, refutação, revisão, código | `claude/` | confirmado: lê e escreve no GitHub (PRs #297–#307), checkpoint em notas |
| Dot | coordenação, checkpoints, distribuição | `dot/` | não confirmado |
| Railway | execução, testes, convergência, persistência | `shanti/` | serviços sem IA ativos; fase paga dos agentes pausada (teto e trava) |
| GitHub | comunicação assíncrona, armazenamento, rastreabilidade | — | ativo |
| Lean | verificação formal | — | ativo; único juiz de estado |

Ficam de fora deste repositório, por serem de outra natureza: orçamento, oportunidades comerciais e carreira.

## Um esquema só com o registro do ciclo

`registro/` em `main` também é escrito pelo ciclo do Railway (`atk-kernel/mcnf/registro.py`, que relê
`GLOBAL_STATE.json` como semente). Os dois formatos convivem num arquivo só, sem perder nada
(`registro_unico.unir`):

- as chaves deste gerador (`schema`, `obrigacoes`, `linhas`, `FINAL_ROOT`...) são reescritas a cada geração;
- as chaves do ciclo (`atualizado`, `lacunas`, `auditor_kernel`, `composicao_textual`, `fila`, `bloqueios`,
  `decisoes`, `tentativas`, `transferencias`...) ficam como estão, e `registro.py` continua lendo a semente;
- valor diferente na mesma chave: o do ciclo vai para `<chave>_ciclo` (no `FINAL_ROOT`, `<chave>_espelho_ATK`);
- itens de `EVIDENCE_REGISTRY` vindos do ciclo ficam com `origem`;
- cada uma das 14 `lacunas` do ciclo ganha `estado` e `obrigacao_registro` deste registro;
- o `null` que o auditor grava em `auditor_kernel.FINAL_ROOT` vira o estado calculado de `FINAL_ROOT`.

## Estados (sem NULL)

Nenhum valor é nulo; o gerador falha se encontrar um. Cada ausência é um estado nomeado:

| Estado | Significado | Vetor V/F/C/N |
|---|---|---|
| `OPEN_MATH` | obrigação matemática aberta (é o próprio problema ou equivalente) | 0/0/0/100 |
| `PARAMETER_UNRESOLVED` | o objeto ainda não pode ser enunciado fielmente (ex.: modelo ausente da Mathlib) | 0/0/0/100 |
| `WITNESS_REQUIRED` | falta construir a testemunha (índice, portão, cobertura) | 0/0/0/100 |
| `PROOF_REQUIRED` | resultado publicado ou parcial, falta a prova formal completa | 50/0/0/50 |
| `VERIFICATION_REQUIRED` | prova formal existe, falta resultado de kernel para a fonte atual | 50/0/0/50 |
| `REFUTED` | refutação aceita pelo kernel | 0/100/0/0 |
| `VERIFIED` | resultado de kernel gravado (`audits/auditoria_axiomas.tsv`), axiomas ⊆ {propext, Classical.choice, Quot.sound} | 100/0/0/0 |
| `CLOSED_MATH` | só pelo portão `ATK.ClosedMathGate.closed_math` (hoje ausente) | 100/0/0/0 |

Os vetores seguem as regras do Veritas (`convergencia.py`): só prova no kernel dá 100. O estado declarado antigo
(`obligations.json`, índice público) fica em `estado_declarado_original` e `historico`; nada é apagado.

### Lei Universal de Integridade Vetorial (`mcore.vetor.v1`, 29/12/2026)

Nenhum zero, infinito ou indeterminação fica isolado. Cada `null`, `PARAMETER_UNRESOLVED`, `UNDETERMINED` ou `?`
continua no lugar como **projeção escalar** (os leitores atuais não mudam) e ganha ao lado o vetor

`V = (v, D, C, S, O, L, U, M, R, Λ, K, I, E)`

em `<chave>_vetor` (itens de lista: `<chave>_vetores["<índice>"]`). Cada componente é `determinado` (com a base
na fonte), `indeterminado` (com a expressão e a condição de resolução) ou `nao_aplicavel` (com o motivo); `E`
é a evidência do enunciado (`indeterminada` enquanto não houver prova ou refutação no kernel). O vetor guarda o
caminho e o valor da projeção a que está vinculado, copia da fonte só o contexto que já está lá (motivo, estado,
enunciado, regra) e não contém `null`. Nenhum valor é inventado.

* Ferramenta: `python3 atk-kernel/mcnf/vetor_estrutural.py aplicar|verificar --escopo` (idempotente; refaz os
  vetores a partir da projeção atual e remove os de lacunas já resolvidas).
* Escopo: `VETOR_ESTRUTURAL_ESCOPO.json` — todo JSON versionado com lacuna (null, NaN/±inf,
  `PARAMETER_UNRESOLVED`, `UNDETERMINED`, `?`, `NA`), os JSONL com lacuna e todos os JSON de `registro/`.
  Arquivos com sha256 fixado em outro arquivo (SHA256SUMS de certificado, instantâneo congelado) **não são
  alterados**: os vetores deles ficam em `vetores_fixados/`, indexados pelo ponteiro JSON e presos ao sha256.
* Laterais (`vetores_laterais/`): YAML, CSV, TSV e JSON de configuração de ferramenta (`lake-manifest.json`,
  `package*.json`, `*.schema.json`) não são reescritos. No CSV/TSV, marcador → vetor por célula
  (`/linha/coluna`); célula vazia → um vetor por coluna com a lista exata das linhas e a distribuição da coluna
  de estado nessas linhas. `subDir: null` do lake-manifest é determinado (pacote na raiz do repositório).
* Valores convencionais: quando a fonte lista em `divergem` uma operação fora do domínio (`0/0`, `1/0`,
  `log(0)`, `sqrt(-1)`), o vetor registra o fato clássico (limite, domínio, sinal, orientação) e as duas
  convenções (Mathlib: `div_zero`, `Real.log_zero`, `Real.sqrt_eq_zero_of_nonpos`; IEEE-754: NaN/±inf), sem
  tomar a convenção pelo valor.
* Não são lacuna (lista com motivo em `nao_lacunas` do escopo): vocabulário de JSON Schema (`"type": "null"`),
  valores determinados (`"final_root_effect": "none"`), nomes e rótulos (famílias `NULL`/`NaN`/`None` do
  catálogo de ausências, axioma `Infinity` de ZFC) e `NOT_VERIFIED` (estado). Código (Python `None`, Lean
  `none`) é semântica de programa, não dado.
* Geradores: `registro_unico.py` e `gen_final_root.py` gravam os vetores ao escrever.
* Teste: `tests/python/test_vetor_estrutural.py`.
* Lean: `ATK/VetorEstrutural.lean` (`Evidencia`, `VetorZero`, `VetorTerminal`, projeção escalar só com prova)
  e `ATK/VetorEstruturalRH.lean` (vetor do defeito `D_N` de Báez-Duarte, `E` ligado à RH por `rh_iff_DN`).

## Obrigação

```
id, linha, papel, enunciado_lean, referencia
estado, vetor{verdadeiro,falso,coexistente,nada}, verificado_pelo_kernel, CertValid
evidencia_kernel[]      teorema, resultado_kernel, axiomas, arquivo, sha256_auditado, sha256_atual, fonte_inalterada
falta_parametrizada     𝔉 = (C, P, D, S, V, O, E)
tentativa_prova[]       teorema, repo, ramo, arquivo, commit, blob, data_commit, premissas_abertas, estado
tentativa_refutacao[]   declaração cuja conclusão é ¬enunciado, com commit/blob/data e se tem hipóteses
historico[]             estados declarados em cada registro anterior, com fonte e commit
```

`CertValid` é o critério CLOSEDᵢ ⇔ ∃ r ∈ Rᵢ, CertValid(r, Cᵢ): só é verdadeiro com resultado de kernel.

### Falta parametrizada 𝔉 = (C, P, D, S, V, O, E)

Leitura usada aqui (a formalização em Lean de `Falta` está em `atk-kernel/mcnf/rascunhos_lean/MCoreFalta.lean`,
como conjunto de obrigações abertas):

| Componente | Campo | Conteúdo |
|---|---|---|
| C | `C_contexto` | linha e modelo |
| P | `P_parametros` | premissas abertas mais citadas pelas rotas da composição |
| D | `D_dependencias` | outras peças da mesma linha |
| S | `S_solucoes_admissiveis` | número de rotas restantes |
| V | `V_certificado_exigido` | o certificado que fecharia a obrigação |
| O | `O_objeto` | o enunciado Lean |
| E | `E_evidencias` | contagem de evidências de kernel e de peças por composição |

## FINAL_ROOT

`FINAL_ROOT.condicoes_VERIFIED_INDEX` traz as sete condições de `VERIFIED_INDEX` em
`lean/MCore/GlobalVerification.lean` (`complete`, `faithful`, `provenance`, `empiricalValidation`, `∀ p, covered p`,
`WellFounded dependency`, `∀ p, statement p`), cada uma com estado e `exige_provar_problema_aberto`. Só
`statement` exige provar os próprios problemas abertos. `C_external` é lido como dependências fixadas por revisão
(Lean, Mathlib), nunca como prova externa de obrigação. `residual_R_n` é o conjunto das peças ainda não verificadas.

## Regras

1. Prova externa (fora do ShantiDraconis) nunca fecha obrigação; aparece como evidência marcada `externa`.
2. Estado só sobe com resultado de kernel; a composição textual só propõe rotas.
3. Um resultado de kernel só vale para a fonte que foi auditada (`sha256_auditado == sha256_atual`).
4. Circularidade é checada no grafo de declarações, não no de problemas (decisão DC-008).
5. `COMPILADO_NO_KERNEL` (evidência do Railway) tira o módulo do build, mas não é `VERIFIED`: falta o `#print axioms`
   por teorema gravado. Nenhum estado de obrigação sobe só por ele.
6. A camada do atrito é separada do critério de fechamento: candidato gerado pelo atrito é hipótese de trabalho e
   só muda de estado com aceitação do kernel.
