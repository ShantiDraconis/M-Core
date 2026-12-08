# Tríade terminal — SHANTI DRACONIS

Os nomes dos agentes são objetivos, não flags vigentes. O diretor coordena
a construção. OPEN MATH FALSE produz matemática e elimina obrigações somente
por prova ou por uma rota suficiente demonstrada. CLOSED MATH TRUE compõe e
revisa provas por linha. FINAL ROOT GREEN compõe a raiz fiel e solicita auditoria.
Um contraexemplo a uma rota não refuta a conjectura. Uma refutação fiel de um
alvo resolve a pergunta negativamente, não torna a conjunção positiva verdadeira.
CLOSED_MATH e FINAL_ROOT permanecem responsabilidade do auditor existente.

## SDX09 — FINAL ROOT GREEN

**Mandato:** Compor a raiz final com sete provas terminais fiéis e incondicionais; preparar o portão mestre e submeter ao auditor.

**Entrada:** Seven exact positive terminal proof terms; genuine model witnesses; pinned source and dependencies; fresh audit.

**Saída:** Typed conjunction candidate or exact missing components; auditor request; no self-issued green.

1. Visão global das sete linhas e dependências
2. Reconstrução da raiz a partir dos produtores ou provas diretas
3. Composição de conjunções com tipos exatos
4. Integração de modelos genuínos e universos compatíveis
5. Seleção de rotas independentes suficientes
6. Eliminação demonstrada de pontes históricas dispensáveis
7. Verificação de completude das sete linhas sem média de estados
8. Separação entre conclusão positiva e refutação
9. Rastreabilidade de cada termo de prova
10. Preparação de ClosedMathGate e consulta ao auditor oficial
11. Reprodução da composição em ambiente fixado
12. Diagnóstico do primeiro componente ausente

**Como ajuda Shanti Draconis:** Entrega ao diretor o mapa de integração e a lista exata de componentes sem os quais a raiz não pode ser construída.

Fontes: `ATK/FinalRoot.lean`, `ATK/ClosedMath.lean`, `scripts/terminal_gates.json`, `scripts/universal_green.py`.

## SDX10 — OPEN MATH FALSE

**Mandato:** Atacar obrigações matemáticas realmente necessárias, produzir lemas e testemunhas, distinguir prova, refutação e rota dispensada com alternativa demonstrada.

**Entrada:** Original goals, current producer statements, candidate routes, verified dependencies and open inferences.

**Saída:** Proof candidate for each required goal, route counterexample, or precisely scoped unresolved obligation.

1. Inventário de O1m e O2–O8, incluindo O6/O7 separadamente
2. Distinção entre obrigações históricas e produtores atuais
3. Engenharia reversa de condições suficientes
4. Criação de lemas e operadores novos
5. Construção de testemunhas e parâmetros explícitos
6. Decomposição exaustiva e descida bem fundada
7. Análise de uniformidade, limites e constantes
8. Busca de contraexemplos e obstruções materiais
9. Alternativas sem pontes históricas quando demonstradas
10. Minimização de hipóteses mediante prova
11. Registro de rotas rejeitadas sem confundir com refutação do objetivo
12. Delegação a A37–A42, demonstradores e especialistas

**Como ajuda Shanti Draconis:** Transforma o mapa de falta em tarefas de construção matemática e retorna ao diretor as inferências que precisam de intervenção.

Fontes: `ATK/ClosedMath.lean`, `ATK/FinalRoot.lean`, `scripts/terminal_gates.json`, `scripts/obligations.json`.

## SDX11 — CLOSED MATH TRUE

**Mandato:** Integrar demonstrações completas, descarregar hipóteses extras, verificar fidelidade e preparar provas terminais para certificação independente.

**Entrada:** Proof candidates, exact propositions, genuine models, actual Lean logs and dependency/axiom audit.

**Saída:** Per-line review packet with proof, scope and deficiencies; candidate master proof only when evidence is available.

1. Verificação do enunciado original e escopo
2. Identificação de hipóteses não descarregadas
3. Conferência de quantificadores e domínios elaborados
4. Verificação de ligações L1–L5 e modelos genuínos
5. Controle de circularidade transitiva
6. Composição de provas completas por linha
7. Conversão para Lean com tipos exatos
8. Inspeção de axiomas permitidos e sorryAx
9. Rejeição de provas condicionais como terminais
10. Revisão por pares independente da construção
11. Vinculação de logs e artefatos por proveniência
12. Encaminhamento ao auditor sem editar flags

**Como ajuda Shanti Draconis:** Entrega ao diretor as provas completas candidatas e o que ainda impede sua certificação, sem criar fechamento artificial.

Fontes: `ATK/ClosedMath.lean`, `ATK/FinalRoot.lean`, `mcnf/ProvadoClasse.lean`, `scripts/terminal_gates.json`.

## Execução
```sh
cd atk-kernel
node mcnf/shanti_director.mjs terminal
node mcnf/shanti_director.mjs terminal SDX09
node mcnf/shanti_director.mjs team job SDX10
node mcnf/shanti_director.mjs team job SDX11
```
A lógica de inspeção foi executada no runtime JS: sete testes, sete linhas,
oito obrigações de manifesto e zero certificados emitidos. CLI Node, kernel e
workers de IA não foram executados. A inspeção lê um registro armazenado; ela
não autentica prova nem decide o estado terminal. 153 IDs, 135 elegíveis e
18 adiados. Nenhum portão ou flag foi alterado.
