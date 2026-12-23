# Motor binário de preenchimento (frente experimental, 23/12/2026)

Teste da proposta de "matemática computacional binária": representar a matemática conhecida como bits,
isolar as posições desconhecidas de cada bloqueio, gerar estados candidatos e eliminar os incompatíveis,
aceitando só o que satisfaz 𝒱(𝒮(M, X)) = 1. Aqui 𝒱 é o kernel do Lean.

Resultado: **REFUTED para o uso como gerador de candidatos nos bloqueios do FINAL_ROOT.** Números em
`RELATORIO.md` e `registro/MOTOR_BINARIO_20261223.json`.

## Os oito operadores, como foram implementados (`motor_binario.py`)

| Operador | Implementação |
| --- | --- |
| Representação binária | bits UTF-8 de cada declaração e assinatura SimHash de 256 bits sobre 1, 2 e 3-gramas de tokens |
| Detecção de lacunas | estado = bits conhecidos do enunciado seguidos de `?` na posição da prova |
| Isolamento | os `?` ficam restritos ao termo de prova, em dois lados: P e ¬P |
| Emaranhamento de relações | distância de Hamming entre assinaturas e sobreposição de bits (Jaccard) com cada teorema do corpus |
| Geração de candidatos | molde de tática × lema, na ordem da relação; molde, saltos e numerais vêm dos bits de π, e, φ e √2 (geradores, nunca axiomas) |
| Eliminação | máscara binária: o símbolo de cabeça da conclusão do lema precisa estar no alvo |
| Síntese | texto Lean de cada candidato |
| Validação | kernel: elabora sem erro, `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}, sem usar o próprio alvo |

A linha de base usa o mesmo orçamento (16 candidatos por arquivo) com táticas comuns (`exact?`, `aesop`,
`simp`, `tauto`, ...) e recuperação de lemas por sobreposição de nomes.

## Conjuntos

- **Alvo:** os bloqueios de `registro/BLOQUEIOS_20261223.json` que têm enunciado Lean (elos do FINAL_ROOT,
  hipóteses nomeadas, obrigações do registro): 67, dos quais 53 enunciados distintos elaboram aqui.
  Cada um nos dois lados (prova e refutação). Os outros 690 bloqueios não têm lacuna demonstrativa
  (evidência desatualizada, workflows, módulos fora do build, termos do atlas sem predicado no kernel).
- **Calibração:** 60 teoremas já provados, com a prova escondida; o próprio teorema e qualquer declaração de
  enunciado idêntico ficam fora do conjunto de lemas e contam como vazamento se aparecerem no termo.

## Ambiente

- Lean 4.34.1 e Mathlib `d13f23b` (release `atk-tooling-mathlib-d13f23b` deste repo). O pino atual do
  atk-kernel é Lean 4.35.0 / Mathlib `56a0058`, cujo cache não é acessível neste ambiente. Tudo o que for
  aceito aqui fica VERIFICATION_REQUIRED até reconferir no pino.
- 178 dos 202 módulos ATK do fecho compilaram nessa Mathlib; 24 caem pela diferença de API (`HasUniqueDiv`,
  cadeia FltRegular), entre eles `ATK.SubelosBeal` (por isso `w_Beal.F1.2` ficou fora).
- Sem Railway, sem API, sem gasto.

## Reproduzir

```
. env.sh                                   # LEAN_PATH para a Mathlib extraída e os .olean do ATK
python3 closure.py <módulos-alvo>          # fecho de imports -> closure.json
python3 build_atk.py closure.json 4        # compila o fecho (não use `lake env`: ele re-clona os pacotes)
# Dump.lean.tmpl -> dump.jsonl (declarações e tipos)
python3 montar_jobs.py dump.jsonl status.json ../../registro/BLOQUEIOS_20261223.json 16 60 jobs.json conjuntos.json
python3 rodar_kernel.py jobs.json run 3    # passo 1 `example`, passo 2 `theorem` + #print axioms + vazamento
python3 analise_bits.py closure.json alvos_curtos.json analise_bits.json
python3 relatorio.py run/resultados.json conjuntos.json analise_bits.json analise_bits_codigo.json \
  ../../registro/BLOQUEIOS_20261223.json ../../registro/MOTOR_BINARIO_20261223.json RELATORIO.md
```

O passo 1 usa `example` porque um `theorem` que falha entra no ambiente com `sorryAx` e o `exact?` dos
candidatos seguintes passa a encontrá-lo.
