# Rota terminal direta (ativa)

Os 14 campos históricos, pontes e ligações não são requisitos independentes da rota direta. `direct_terminal_gates.json` fixa cinco enunciados, mantém Hodge e Yang–Mills explicitamente não vinculados, sem substitutos de brinquedo. Não existe certificado enquanto essas definições fiéis e as sete provas não estiverem disponíveis.

Envie prova completa em `ATK/Terminal/Direct/<ID>.lean`, namespace `ATK.Terminal.Direct.<ID>`, teorema `terminal`. Alternativa: `<ID>Refutacao.lean`, namespace correspondente e teorema `refutacao`. Qualquer rota dedutiva válida é aceitável. O auditor exige build do módulo e segunda compilação com o alvo totalmente qualificado e auditoria de axiomas; caminhos intermediários e status históricos não contam. Quando as sete provas existirem, compõe e compila uma testemunha da conjunção. Refutação conta para RESOLVED, não CLOSED_MATH. Candidatos não completados não são portões.

O relatório do ciclo é persistido em `/data/agentes/registro/direct-terminal-*.json`, referenciado por GLOBAL_STATE.json. O auditor histórico permanece diagnosticamente separado. Nenhum enunciado pode ser substituído por definição arbitrária; alterações das duas definições pendentes exigem demonstração de fidelidade e revisão do código/configuração. A indexação de commits permanece independente.

Testes de orquestração (simulados): `cd atk-kernel/scripts && python3 -m unittest -v test_direct_terminal`. Não são provas matemáticas.
