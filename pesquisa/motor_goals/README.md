# Motor de formalização sobre os goals do Lean (24/12/2026)

Substitui o motor binário (REFUTED como gerador de candidatos, `registro/MOTOR_BINARIO_20261223.json`).
Este motor trabalha sobre o estado de prova do Lean: reduz cada bloqueio matemático à menor folha que
falta, enunciada no Lean, com certificado do kernel de que as folhas implicam o alvo, e fecha no kernel
o que for só formalização. O kernel é o único validador.

Registro: `registro/MOTOR_GOALS_20261224.json`. Detalhe por alvo: `resultados/final.json`.

## Passos (`MotorCore.lean`, comando `#motor_goals`)

1. **Alvo exato:** o nome Lean do bloqueio, com a cabeça ATK/MCore desdobrada.
2. **Reescritas pelo grafo M-Core:** até 40 teoremas cuja conclusão, ou um lado de `↔`, é o alvo, orientados
   para `… → alvo`. Hipótese que menciona o alvo é recusada (não circularidade).
3. **Decomposição:** `∧`/`↔` em dois goals, `∀`/`→` por `intro`; o que sobra são as folhas. Para a redução
   escolhida, o teorema `folhas → alvo` é aceito pelo kernel (`MotorGoals.reducao_i`).
4. **Subdivisão por casos já cobertos:** numa folha `∀ xs, Q`, cada teorema do grafo que prova `Q` sob uma
   condição `C` sobre as variáveis corta o caso; o resíduo é `∀ xs, ¬C₁ → … → ¬Cₘ → Q`, com certificado
   `resíduo → folha`.
5. **Candidatos:** triagem barata e `exact?` em toda folha; nas três melhores reduções, táticas comuns,
   seis premissas do grafo por semelhança de constantes e `exact?`; para a refutação, `¬folha` com
   `decide`, `norm_num`, `simp`, `push_neg`.
6. **Validação:** `addDecl` no kernel; aceito só com axiomas padrão, sem `sorry` e sem dependência de
   módulo fora de Lean/Mathlib/ATK (a prova externa GRH é recusada).
7. **Folha mínima:** reduções fechadas primeiro; depois equivalentes antes de suficientes; depois menos
   folhas; depois menor tamanho com as definições de `Prop` desdobradas (estrutura ATK opaca pesa 200).
8. **Linha de base:** o mesmo repertório de táticas no alvo inteiro, sem decomposição nem grafo.

`Descarga.lean.tail` (comando `#descarregar`) casa por tipo as hipóteses dos 158 elos condicionais com as
15 provas de `provas_descarga.txt`, sem descarregar hipótese que mencione o próprio alvo.

## Resultado nesta rodada (Lean 4.34.1, Mathlib d13f23b)

- 50 alvos processados (30 elos do FINAL_ROOT, 20 obrigações e hipóteses nomeadas distintas); 50
  certificados de redução aceitos.
- Fechados: motor 5, busca comum 3 (os 3 também no motor). Só o motor: RH.c.pi01 e B4.
- Nenhuma folha mínima dos sete foi fechada. FINAL_ROOT_CLASSICAL continua 0/7.
- Achado: `ATK.LogicaClassica.Pi01` é vácuo (vale para toda proposição); ver `Vacuidade.lean`.
- RH.1, RH.4 e O1m reduzem, com certificado, à folha `RiemannHypothesis`.
- Descarga dos 158: 116 elaboram aqui; 6 integralmente descarregados, 24 só com parâmetros, 53
  condicionados ao próprio alvo, 33 com hipótese aberta; 42 dependem de `ATK.ZeroClasses.Hadamard`, que
  não compila na d13f23b.
- Tudo o que o kernel aceitou aqui fica VERIFICATION_REQUIRED até reconferir no pino (Lean 4.35.0,
  Mathlib 56a0058). Os 192 termos do atlas (`PARAMETRO_OU_TERMO`) não têm enunciado Lean.

## Rodar

Local (como nesta rodada): `. env.sh`, `python3 closure.py <módulos>`, `python3 build_atk.py closure.json 4`,
`lean -o out/MotorCore.olean MotorCore.lean`, depois um arquivo com os imports do fecho e
`#motor_goals "alvos.txt" "saida.json"`.

Railway (no pino, sem IA externa): `bash /src/pesquisa/motor_goals/motor-goals.sh` no serviço
`mcore-lean-audit`, com o mesmo volume `/data` da auditoria. Não foi executado: espera o sim do titular
(custo estimado no registro).
