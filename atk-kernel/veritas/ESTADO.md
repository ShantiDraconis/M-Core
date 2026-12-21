# Estado Veritas — ShantiDraconis/M-Core (atk-kernel)

Calculado por `veritas/veritas_estado.py` a partir de `veritas/hipoteses.json`, `veritas/regras.json` e da varredura dos arquivos `.lean`. **Não edite à mão: rode o script.**

Cada linha é um vetor (pró, contra) em %. V = verdadeiro, F = falso, C = coexistente (erro), N = nada (falta de evidência); V + F + C + N = 100. O percentual mede **certificação**, não probabilidade de ser verdade: só prova no kernel com registro de compilação dá 100. Nada aqui remove hipótese; uma hipótese só sai quando há prova.

Obrigações, pontes e ligações vêm de `scripts/obligations.json`; as linhas, de `scripts/terminal_gates.json`. O juiz continua sendo `scripts/universal_green.py`, que não foi alterado. Os quatro estados do juiz (PROVADA, REFUTADA, ABERTA, INCONSISTENTE) são exatamente os quatro vetores puros de Belnap: (100,0), (0,100), (0,0) e (100,100). A varredura cobre `ATK/`.

## Resumo

- itens: 24 (0 só da varredura, sem evidência registrada)
- VERDADEIRO (booleano): 6
- nada: 10
- verdadeiro parcial: 8

## Linhas (∧ das peças)

| linha | peças | V | F | C | N | classe |
|---|---|---|---|---|---|---|
| RH | B1, O1m | 50 | 0 | 0 | 50 | verdadeiro parcial |
| Beal | O2 | 0 | 0 | 0 | 100 | nada |
| NS | B3, O3, L1 | 0 | 0 | 0 | 100 | nada |
| PNP | B4, O4, L2 | 0 | 0 | 0 | 100 | nada |
| Hodge | B5, O5, L3 | 0 | 0 | 0 | 100 | nada |
| BSD | B6, O6, O7, L4 | 0 | 0 | 0 | 100 | nada |
| YM | B7, O8, L5 | 0 | 0 | 0 | 100 | nada |

## Itens

| id | tipo | V | F | C | N | classe | cota / forma corrigida | remoção |
|---|---|---|---|---|---|---|---|---|
| `O1m` | obrigação ABERTA | 50 | 0 | 0 | 50 | verdadeiro parcial |  | reproduzir o portão RH em CI (sobe para 100) e corrigir o status OPEN_MATH em obligations.json |
| `B1` | obrigação PONTE | 100 | 0 | 0 | 0 | VERDADEIRO (booleano) |  |  |
| `B2` | obrigação PONTE | 50 | 0 | 0 | 50 | verdadeiro parcial |  |  |
| `B3` | obrigação PONTE | 100 | 0 | 0 | 0 | VERDADEIRO (booleano) |  |  |
| `B4` | obrigação PONTE | 100 | 0 | 0 | 0 | VERDADEIRO (booleano) |  |  |
| `B5` | obrigação PONTE | 50 | 0 | 0 | 50 | verdadeiro parcial |  |  |
| `B6` | obrigação PONTE | 50 | 0 | 0 | 50 | verdadeiro parcial |  |  |
| `B7` | obrigação PONTE | 50 | 0 | 0 | 50 | verdadeiro parcial |  |  |
| `B8` | obrigação PONTE | 50 | 0 | 0 | 50 | verdadeiro parcial |  |  |
| `O1` | obrigação ABERTA | 0 | 0 | 0 | 100 | nada |  |  |
| `O2` | obrigação ABERTA | 0 | 0 | 0 | 100 | nada |  |  |
| `O3` | obrigação ABERTA | 0 | 0 | 0 | 100 | nada |  |  |
| `O4` | obrigação ABERTA | 0 | 0 | 0 | 100 | nada |  |  |
| `O5` | obrigação ABERTA | 0 | 0 | 0 | 100 | nada |  |  |
| `O6` | obrigação ABERTA | 0 | 0 | 0 | 100 | nada |  |  |
| `O7` | obrigação ABERTA | 0 | 0 | 0 | 100 | nada |  |  |
| `O8` | obrigação ABERTA | 0 | 0 | 0 | 100 | nada |  |  |
| `L1` | obrigação LIGAÇÃO | 100 | 0 | 0 | 0 | VERDADEIRO (booleano) |  |  |
| `L2` | obrigação LIGAÇÃO | 100 | 0 | 0 | 0 | VERDADEIRO (booleano) |  |  |
| `L3` | obrigação LIGAÇÃO | 0 | 0 | 0 | 100 | nada |  |  |
| `L4` | obrigação LIGAÇÃO | 50 | 0 | 0 | 50 | verdadeiro parcial |  |  |
| `L5` | obrigação LIGAÇÃO | 0 | 0 | 0 | 100 | nada |  |  |
| `B9` | obrigação PONTE | 100 | 0 | 0 | 0 | VERDADEIRO (booleano) |  |  |
| `B10` | obrigação PONTE | 50 | 0 | 0 | 50 | verdadeiro parcial |  |  |

## Evidências

### `O1m`

Enunciado: Tendsto ATK.Conditional.Riemann.DN atTop (nhds 0)

- pro 50 (prova_kernel_local): audits/rh_portao_certificado.json: ATK.Terminal.RH.produtor := rh_iff_DN.mp riemannHypothesis (lsernau/grh-lean@72fead1), Lean 4.35.0, Mathlib 56a0058, 9898 jobs, 0 erros, axiomas padrão; build local de 2 CPUs, não reproduzido em CI

## Regras

| evidência | grau | significado |
|---|---|---|
| `prova_kernel_ci` | 100 | prova aceita pelo kernel do Lean, com registro de compilação (CI ou certificado do portão), só axiomas padrão |
| `prova_kernel_local` | 50 | prova aceita pelo kernel só em build local, ainda não reproduzida |
| `prova_explicita_nao_compilada` | 50 | termo de prova escrito, sem sorry, que ainda não passou pelo kernel |
| `teorema_mathlib` | 50 | o enunciado (ou um equivalente direto) já é teorema da Mathlib, mas não está ligado aqui |
| `literatura` | 50 | resultado publicado e aceito, não formalizado |
| `verificacao_intervalar` | 50 | verificação numérica rigorosa (aritmética intervalar) fora do kernel; vale só até a cota |
| `contraexemplo_explicito` | 50 | contraexemplo concreto escrito, ainda não checado no kernel |
| `contraexemplo_kernel` | 100 | refutação aceita pelo kernel com registro de compilação |
| `inconsistencia_explicita` | 50 | derivação de False a partir dos axiomas do arquivo, escrita e não checada no kernel; a teoria do arquivo fica coexistente |
| `argumento_escrito` | 50 | argumento matemático completo escrito em prosa, não formalizado |
| `contraexemplo_kernel_local` | 50 | refutação aceita pelo kernel só em build local, ainda não reproduzida em CI |
| `inconsistencia_kernel_local` | 50 | derivação de False aceita pelo kernel só em build local; a teoria do arquivo fica coexistente |
| `nenhuma` | 0 | sem evidência registrada |
