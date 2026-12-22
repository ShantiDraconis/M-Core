# Termos e parâmetros: estado e vínculo (22/12/2026)

Fonte completa: `registro/PARAMETROS_TERMOS.json`. Atlas novo: `universal/atlas_parametros_convergencia_v1_5.json` (o 1.4 fica como histórico). Nenhum valor numérico foi inventado: o que não tem valor estabelecido recebe estado.

## w_i (Lean: ATK.TerminalObligationAudit.obrigacoes)

| w_i | estado | enunciado fiel |
|---|---|---|
| w_RH | PROOF_REQUIRED | True |
| w_PNP | PROOF_REQUIRED | True |
| w_NS | PROOF_REQUIRED | True |
| w_YM | PROOF_REQUIRED | True |
| w_BSD | PROOF_REQUIRED | True |
| w_Hodge | WITNESS_REQUIRED | False |
| w_Beal | PROOF_REQUIRED | True |

## Termos do atlas por problema

| problema | w_i | lacunas | elos de cadeia | estados |
|---|---|---|---|---|
| RH | w_RH | O1 | RH_CD3, RH_DInf, RH_Edrei, RH_TN | PARAMETER_UNRESOLVED 18, OPEN_MATH 4, PROOF_REQUIRED 2, VERIFICATION_REQUIRED 2, VERIFIED 1 |
| PNP | w_PNP | O4 | nenhum registrado | PARAMETER_UNRESOLVED 24, VERIFICATION_REQUIRED 2, PROOF_REQUIRED 1, VERIFIED 1 |
| NS | w_NS | O3, B3 | NS_Desigualdade | PARAMETER_UNRESOLVED 24, VERIFICATION_REQUIRED 2, PROOF_REQUIRED 1, VERIFIED 1 |
| HODGE | w_Hodge | O5, B5 | nenhum registrado | PARAMETER_UNRESOLVED 25, VERIFICATION_REQUIRED 2, WITNESS_REQUIRED 1 |
| BSD | w_BSD | O6, O7, B6, Mmod, MW | nenhum registrado | PARAMETER_UNRESOLVED 24, PROOF_REQUIRED 2, VERIFICATION_REQUIRED 2 |
| YM | w_YM | O8, B7 | nenhum registrado | PARAMETER_UNRESOLVED 24, PROOF_REQUIRED 2, VERIFICATION_REQUIRED 2 |
| PC | nenhum | fora do FINAL_ROOT | nenhum registrado | PARAMETER_UNRESOLVED 25, VERIFICATION_REQUIRED 2, OPEN_MATH 1 |

Beal não tem bloco no atlas (o atlas traz Poincaré, que não é w_i): w_Beal, lacuna O2, elo Beal_Caixas; parâmetros de convergência ficam PARAMETER_UNRESOLVED.

## Termos de status substituídos

| termo antigo | estado novo | regra |
|---|---|---|
| NO_TERMINAL_CERTIFICATE_ESTABLISHED_HERE | estado do w_i | mathematical_status = estado do w_i no Lean |
| NOT_VERIFIED / NOT_EXECUTED | VERIFICATION_REQUIRED | nenhum valor do bloco passou pelo kernel |
| KNOWN_CRITERION_REQUIRES_FORMAL_AUDIT (RH) | VERIFIED | ponte B1 (Báez-Duarte) verificada no kernel |
| NOT_ESTABLISHED_HERE (PNP, NS) | VERIFIED | ligações L2/L1 e pontes B4/B3 verificadas |
| faithful_bridge_status YM | PROOF_REQUIRED | w_YM usa YM_OS (fiel); falta OS → Wightman |
| UNDETERMINED p, q, c, integral, x±, λ±, B, C, D, H, A, R | PARAMETER_UNRESOLVED | existência ou definição não estabelecida |
| UNDETERMINED limit RH (positivo) | OPEN_MATH | é RH_DInf / O1m |
| UNDETERMINED limit RH (negativo) | OPEN_MATH | `ATK.MapaLacunas.nao_rh_de_menor`: um menor negativo já basta para ¬RH (RH_Edrei fechado) |

## Nulos substituídos (35)

- `FINAL_ROOT.json` `/laws/unique_after_semantic_deduplication` → PARAMETER_UNRESOLVED: contagem depende de um critério de deduplicação semântica que não está definido em Audit/UNIVERSAL_LAW_ATLAS.json; 101 registros brutos
- `universal/PI_PRODUCER_INTEGRATION.json` `/final_root` → WITNESS_REQUIRED: nenhum dos produtores tem habitante; sem testemunha não há termo do FINAL_ROOT do ecossistema Pi
- `universal/UNIVERSAL_UNCONDITIONAL_TERMINAL_PROOFS.json` `/final_root_math` → VERIFICATION_REQUIRED: termo fora do vocabulário de estados
- `universal/UNIVERSAL_MASTER_INDEX.json` `/external_ecosystems/Pi314T/final_root` → WITNESS_REQUIRED: igual a universal/PI_PRODUCER_INTEGRATION.json#/final_root
- `universal/UNIVERSAL_MASTER_INDEX.json` `/universal_bidirectional_registries/history_expansion_20261216/changes/0/coverage/indexed_percentage` → VERIFICATION_REQUIRED: cobertura não medida na expansão de 16/12
- `universal/UNIVERSAL_MASTER_INDEX.json` `/universal_bidirectional_registries/history_expansion_20261216/changes/1/coverage/total` → VERIFICATION_REQUIRED: cobertura não medida na expansão de 16/12
- `universal/UNIVERSAL_UNCONDITIONAL_TERMINAL_PROOFS.json` `/conditional_routes/*/field_of` (19) → NAO_APLICAVEL: theorem, não campo de structure; rotas ligadas às lacunas O1, O2, O4, O5
- `universal/PI_PRODUCER_INTEGRATION.json` `/half_producers/*/inhabitant` (10) → WITNESS_REQUIRED: produtores especificados sem habitante

## Índice Lean enriquecido

`universal/UNIVERSAL_LEAN_MASTER_INDEX.json`: 371 de 371 arquivos com commit completo, blob, branch, lean-toolchain e commit da Mathlib resolvidos pelo git; imports omitidos para repositórios privados.

## Não alterados

- universal/UNIVERSAL_MASTER_INDEX.json (historical_certificate_recovery.*, historical_certificate_payloads.*, archived_route_metadata.*): cópias literais de registros históricos; alterar quebraria a correspondência com o blob de origem
- universal/UNIVERSAL_GIT_HISTORY_INDEX.json (commits[].parents, commits[].tree): campos de metadados git de commits não lidos; não são parâmetros matemáticos
- universal/UNIVERSAL_JSON_GRAPH.json, universal/UNIVERSAL_PYTHON_MASTER_INDEX.json, universal/UNIVERSAL_PROOF_CHAIN_INDEX.json, universal/UNIFIED_KERNEL_LOG_20261221.json (metadados nulos): índices de inventário/log, não termos matemáticos; ficam para o gerador de cada um
- universal/lake-manifest.json (packages[].subDir): formato exigido pelo Lake: null é o valor válido para pacote sem subdiretório
- registro/GLOBAL_STATE.json (todo): gerado por atk-kernel/mcnf/registro_unico.py a cada ciclo do Railway; edição manual seria sobrescrita
