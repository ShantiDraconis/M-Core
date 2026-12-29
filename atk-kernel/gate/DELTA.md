# Delta do kernel: o que deve conter e quais arquivos o formam

O delta é o conjunto de módulos `ATK.*` que o kernel ainda não julgou na forma atual. Um módulo só volta a
compilar quando o par **(sha256 do arquivo, fecho_sha256)** nunca foi julgado: `fecho_sha256` é o sha256 de
cada módulo do fecho de imports ATK e do `gate/PIN.sha256` (toolchain Lean e revisão da Mathlib). Não é preciso
um arquivo Lean próprio: o `lake build` compila cada módulo pelo nome e o `lake env lean` audita o
`#print axioms` do próprio arquivo.

## O que cada módulo do delta deve ter

| Campo | Onde fica |
|---|---|
| módulo e arquivo | `gate/delta_plano.json` |
| sha256 do arquivo e fecho_sha256 | `gate/delta_plano.json` (antes) e cada `DELTA_RESULT` (depois) |
| motivo (`NUNCA_COMPILADO`, `FONTE_MUDOU`, `FECHO_MUDOU`) | `gate/delta_plano.json` |
| lote e dependências dentro do delta | `gate/delta_lotes.json` |
| estado no plano (`PENDENTE`, `JA_JULGADO`, `FORA_DA_RODADA`) | `gate/delta_plano.json` |
| resultado do kernel (estado, axiomas, commit, implantação) | `registro/KERNEL_DELTA.json` |

## Arquivos e ordem

1. `python3 -I gate/gerar_delta.py --fecho --registro ../registro/KERNEL_DELTA.json` → `gate/delta_modules.txt`
   (tira o que o kernel já aceitou com a mesma fonte, fecho e pins).
2. (opcional) restringir a rodada ao gasto aprovado; o resto vai para `gate/delta_fora_desta_rodada.txt`.
3. `python3 -I gate/gerar_lotes.py` → `gate/delta_lotes.json` (ordem topológica).
4. `python3 -I gate/plano_delta.py` → `gate/delta_plano.json` (sha256, fecho, motivo e estado por módulo).
5. No gate: `GATE_MODE=delta bash gate/run_targets.sh` roda `gate/delta_lotes.py`, que grava uma linha
   `DELTA_RESULT` por módulo ao terminar (teto `GATE_USD_TOTAL`, `GATE_USD_LOTE`).
6. Da raiz: `python3 -I atk-kernel/gate/registrar_delta.py LOG --commit SHA` → `registro/KERNEL_DELTA.json`.

Nada aqui promove obrigação: o estado de cada obrigação vem de `registro/GLOBAL_STATE.json`, regenerado a partir
de `registro/KERNEL_DELTA.json`.
