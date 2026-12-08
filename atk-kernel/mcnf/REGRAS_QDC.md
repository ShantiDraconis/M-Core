# Regras para julgar quantificadores, domínio e circularidade (Q, D, C)

Implementação: `mcnf/julgar.py`, chamada por `mcnf/gerar_registro.py`.
Escala: 0 não · 1 desconhecido · 2 sim. Sem arquivo do portão → 1. Sub-check falhou → 0.
Algum sub-check sem dados → 1. Só há 2 com todos os sub-checks passando e evidência (teorema + motivo).
Os juízes são SINTÁTICOS e conservadores: erram para 0/1, nunca declaram resultado.

## Q — quantificadores
- Q1 todo binder de ∀/∃ tem tipo explícito (`ε : ℝ`, não `ε > 0`, não `N`). [implementado]
- Q2 sem autoImplicit. [implementado]
- Q3 assinatura de alternância (ex.: `AEE`) igual à oficial: exige o campo `quantifier_signature` em `terminal_gates.json`. [implementado; campo ainda não existe → 1]
- Q4 não-vacuidade: existe instância concreta do enunciado (ex.: `DN_zero_eq_one`, `DN_lt_one` já provados). [manual]
- Q5 sem valor-lixo: toda ∫, ⨅, `/`, `⁻¹`, `log`, `√`, `rpow`, `Int.fract` tem condição lateral registrada. [manual; exemplo RH: `integrable_residual` EXISTE em `ATK/RiemannFaithful.lean:108`, então ∫ em `residualSq` não é 0 por não-integrabilidade]

## D — domínio
- D1 binders tipados, sem `_`. [implementado]
- D2 intervalos com predicado explícito (`0 < t`). [manual]
- D3 tipos do produtor ⊆ tipos oficiais: campo `domain_types` em `terminal_gates.json`. [implementado; campo ausente → 1]
- D4 nenhum domínio `Prop` solto. [implementado]
- D5 espaço de medida e domínio de integração explícitos (RH: `Ioi 0`, Lebesgue). [manual]
- D6 casos de fronteira checados (RH: `DN 0 = 1`, `DN_zero_eq_one`). [manual]

## C — circularidade
- C1 grafo de imports de `ATK/**` sem ciclo (hoje: 483 módulos, 0 ciclos). [implementado; só vira 2 com arquivo do portão]
- C2 o corpo do teorema do portão não cita o próprio nome (3.5). [implementado]
- C3 a prova não usa o enunciado oficial (`statement_root`) como dependência (3.3). [implementado]
- C4 a ligação não importa o módulo do produtor (3.4). [pendente: precisa do módulo da ligação]
- C5 proibido `rh_iff_DN.mp` no sentido terminal e membros da classe de equivalência de RH como "novo". [manual]
- C6 congelar hash do enunciado antes de tentar a prova. [pendente]

## Beal, ponte B2 (regra 4)
`juiz_ponte_B2(tsv, nome)`: 4.1/4.2 no TSV com OK e axiomas padrão. 4.3/4.4 exigem ler o enunciado de Beal. Não ligado ainda ao gerador (nome da ponte não está em `terminal_gates.json`).

## Declaração (regra única)
`declarar_certificado`: Certificado só se todas as 14 exigências = 2, arquivo do portão existe, TSV OK com axiomas padrão, auditor recalculou (`status_calculado.py --rodar`), JSON não editado à mão e o certificado não é condicional. Caso contrário "Unresolved" com causas.
Hoje: as sete linhas Unresolved; falta 17 (RH, NS, PNP), 19 (Beal), 23 (Hodge, BSD, YM); UNIVERSAL_GREEN=false, CLOSED_MATH=false, FINAL_ROOT=null.
Os parâmetros `auditor_recalculou` e `json_editado_a_mao` estão fixos em False no gerador: a detecção de edição manual e a leitura do carimbo do auditor ainda não existem.
