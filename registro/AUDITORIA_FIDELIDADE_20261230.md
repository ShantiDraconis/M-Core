# Auditoria de fidelidade do FINAL_ROOT real (30/12/2026)

**Pergunta:** alguma das 11 folhas, dos 14 campos de `Lacunas` ou dos 4 metadados de `SReal` admite
uma testemunha formal que não corresponde ao problema clássico?

**Resposta curta:** sim, em três pontos.

1. Os 4 metadados são parâmetros livres.
2. As 4 folhas de Hodge e Yang–Mills não são decididas pela especificação.
3. O alvo de Navier–Stokes do FINAL_ROOT é mais forte que o problema do Clay.

Detalhe em `AUDITORIA_FIDELIDADE_20261230.json`.

## Compilação

| verificação | estado |
|---|---|
| CI do M-Core | **parado**: `startup_failure` em todos os workflows desde 27/12 (último sucesso em 25/11) |
| build integral com Mathlib | **não executado**: o cache da Mathlib está bloqueado nesta sessão e a máquina tem 2 CPUs e 7 GB |
| réplica sem Mathlib (mesmas definições, ℝ ↦ ℤ), Lean 4.35.0 | 3 módulos e 14 teoremas checados; axiomas: `propext` e os fechos simulados (`B3`, `mordellWeil`, `modularidade_of_refined`, `herdado_zeroFora_vazio`), que no kernel são teoremas |

Ninguém deve declarar certificação antes do build real e do `#print axioms` no kernel.

## Achados

| item | fidelidade | evidência Lean |
|---|---|---|
| metadados `complete`, `faithful`, `provenance`, `empiricalValidation` | parâmetros livres | `metadado_falso_esvazia`, `metadados_verdadeiros` |
| `hodgeB5`, `hodgeO5` | não decididas: H é livre | `hodgeTudo` ⊨ e `hodgeNada` ⊭ (`folhas_hodge_ym_nao_decididas`) |
| `ymB7`, `ymO8` | não decididas: Y é livre | `ymTudo` ⊨ e `ymNada` ⊭ |
| FINAL_ROOT com modelos triviais | 4 folhas e 4 metadados preenchidos sem matemática | `final_root_trivial_iff` |
| alvo clássico de Hodge e YM | relativo ao modelo | `alvo_hodge_ym_trivial` |
| `nsO3` / `NSReal` | mais forte que o Clay: exige a alternativa (A); o Clay é A ∨ B ∨ C ∨ D | `ATK.NSFechamentoC.navierStokes` já fecha A ∨ B ∨ C ∨ D por (C), por herança externa (OpenAI) |
| `rh` | fiel (é o `RiemannHypothesis` da Mathlib) | já preenchida por herança: `ATK.HerancaRH.herdado_zeroFora_vazio` (grh-lean, Alpöge/Claude) |
| `modularidade` | o nome promete mais que o enunciado (continuação inteira de L(E,s), não Wiles) | fechada só via `bsdO7`, que está aberta |
| universos | os modelos concretos da Mathlib (`HodgeModel.{1,0}`, `YMModel.{1,0,1}`) não cabem no FINAL_ROOT (`.{0,0}`, `.{0,0,0}`) | `ModelosConcretos20261229.lean` |
| `beal`, `pnp`, `bsdB6`, `bsdO6`, `bsdO7`, `mordellWeil`, `nsB3` | fiéis | — |

## Correção implementada (sem apagar nada)

- **`ATK/Oraculo/Fidelidade20261230.lean`:** contramodelos e teoremas da brecha.
- **`ATK/Oraculo/GateFidelidade20261230.lean`:**
  - `Estatuto` com 7 valores: abstrato, condicional, instância, modelo fiel, herança externa, universal, terminal. Só `universal` e `terminal` fecham.
  - `GateHodge` e `GateYM` são condições necessárias do modelo fiel, não suficientes: domínio não vazio, nenhum predicado constante, monotonia do gap e da taxa de decaimento.
  - Os gates não embutem a conclusão: `gate_hodge_nao_decide` e `gate_ym_nao_decide` exibem modelos que passam no gate com a conjectura verdadeira e outros com ela falsa.
  - `SRealAuditado` troca o `faithful` livre pelos gates. `auditado_rejeita_triviais` mostra que ele rejeita `hodgeTudo`, `vacuousHodge`, `ymTudo` e `vacuousYM`; `auditado_implica_original` mostra que a auditoria só restringe.
- **`ATK/Oraculo/HerancaFolhas20261230.lean`** (raiz `ATKExterno`, que segue a decisão de 21/12: prova externa não fecha linha): a folha `rh` entra com estatuto `herancaExterna`. Pelo `auditado_com_heranca_iff`, o FINAL_ROOT auditado equivale aos dois gates mais as **10 folhas restantes**.
- **`registro/INSTANCIAS_CERTIFICADAS_20261230.json`:** instâncias de BSD, RH, Beal, YM 2D e P vs NP, e parâmetros exatos de Hodge, NS e YM. Todas marcadas como instância ou parâmetro, nunca como universal.
- **`pesquisa/incognitas_20261230/`:** scripts e resultados das duas rodadas de cálculo, com nota de atualização sobre RH e NS.

## Rodada 2: decisões do usuário aplicadas

| decisão | implementação |
|---|---|
| contar provas externas após verificar a correspondência | `registro/FECHAMENTOS_20261230.json`: tipos `matematico_proprio` e `heranca_externa` (estatuto Lean `herancaExterna`); FECH-RH e FECH-NS-CLAY com origem, autoria, licença, datas e verificações separadas (kernel, enunciado, institucional) |
| NS: alvos separados | `NavierStokesAlvos20261230`: `alvoClay`, (A) nas duas codificações, (B), (C), (D); cada alternativa ⇒ `alvoClay`; FINAL_ROOT ⇒ (A) real. `NavierStokesHeranca20261230`: `alvoClay_herdado` por (C). Ponte `NSReal ↔ ClayA` registrada como obrigação nova |
| universos | `Universos20261230` (aditivo): `LacunasU`, `SRealU`, `SRealAuditadoU`; transportes `lacunasU_iff`, `final_rootU_iff_legado`, `auditadoU_iff_auditado`; `concreto_nonempty_iff` torna admissíveis os modelos concretos da Mathlib (universo 1) |
| metadados com conteúdo | `complete := Completa H Y` (provado: `completa`); `faithful := GateHodge ∧ GateYM`; `provenance`/`empiricalValidation`: `atk-kernel/mcnf/verificar_metadados_20261230.py` (18/18) |
| nulo do `test_sem_nulos` | `KERNEL_DELTA.json`: `commit_fonte` = `1f27158325ef529c1cc1fcfed7605e2859d277a1`, o commit cujo `NSFechamentoC.lean` tem o sha256 registrado; 39/39 testes Python |
| compilação | executor alternativo gratuito `ShantiDraconis/clay-riemann-proof@ci/mcore-kernel-check` (branch órfã): build com cache da Mathlib, `#print axioms`, `leanchecker`; job na fila |
| Dot | `registro/MANIFESTO_RECONCILIACAO_20261230.json` (78 produtores, hashes, consumidores, cruzamento com o PR #500) |

## Decisões do autor (rodada 1)

1. Contar herança externa com estatuto `herancaExterna`: RH pela grh-lean e o Navier–Stokes do Clay por (C), da OpenAI.
2. Escolher o alvo de NS do FINAL_ROOT: (A), como está hoje, ou o enunciado do Clay, A ∨ B ∨ C ∨ D.
3. Trocar `SReal` por `SRealAuditado` nos consumidores e generalizar os universos para admitir os modelos concretos (próximo PR).

## Para o Dot

Reconciliar os IDs e as contagens do registro mestre (M-private, fora desta sessão) com esta auditoria. Nenhuma contagem oficial foi alterada aqui.
