# SHANTI DRACONIS — carga integral de investigação matemática

O diretor pode criar novas rotas, definições, operadores, lemas e modelos; não
depende de Claude, de uma prova anterior nem de aceitação externa para pesquisar.
Este programa de pesquisa não garante a solução de conjecturas e não concede
autoridade para declarar uma prova sem evidência. O enunciado oficial é fixo;
uma alternativa precisa preservar a sua semântica.

## 8 áreas e 48 competências de estudo
### FND — Fundamentos e MCNF
- Lógica clássica e construtiva; teoria de tipos dependentes
- Teoria dos conjuntos, cardinalidade, ordinais e recursão transfinita
- Álgebra universal, reticulados, domínios e semântica de estados
- Teoria das categorias, funtores e propriedades universais
- Definições totais, Option/Except e extensão de operações parciais
- Modelos e consistência relativa; independência não implica falsidade

### AN — Análise
- Análise real e complexa; funções meromorfas
- Espaços de Banach e Hilbert; operadores não limitados
- Teoria da medida, integração e convergência dominada
- Análise harmônica, Fourier, Mellin, Littlewood–Paley
- Coerção, formas quadráticas, cálculo variacional
- Estimativas uniformes, compactação, concentração e limites

### NT — Aritmética
- Teoria analítica dos números e funções zeta/L
- Valorações p-ádicas, congruências e descida
- Equações diofantinas, curvas de Frey e condutor
- Representações de Galois e modularidade
- Formas modulares, redução de nível e casos excepcionais
- Teoria algébrica dos números e aritmética de curvas elípticas

### GEO — Geometria e topologia
- Geometria algébrica, esquemas e variedades projetivas
- Geometria diferencial e simplética
- Cohomologia singular, de Rham e Hodge
- Classes de ciclos, motivos e correspondências
- Topologia algébrica, homotopia e invariantes
- Feixes, fibrados e conexões

### PDE — EDP e sistemas dinâmicos
- Existência local, regularidade e critérios de continuação
- Energia, enstrofia, vorticidade e escalas críticas
- Estimativas Sobolev, interpolação e produto
- Pressão, Biot–Savart, transporte e estiramento
- Soluções fracas, compactação e unicidade
- Recorrências, Lyapunov, dissipação e pisos

### CS — Complexidade e lógica computacional
- Máquinas de Turing, linguagens e classes P/NP
- Reduções, SAT e Cook–Levin
- Circuitos, fórmulas e limites inferiores
- Relativização, provas naturais e algebrização
- Complexidade de prova, diagonalização e hierarquias
- Distinção entre instâncias finitas e limites assintóticos

### QFT — Física matemática
- Grupos de Lie compactos simples e representações
- Teoria de calibre, conexões e curvatura
- Medidas euclidianas e axiomas Osterwalder–Schrader
- Reconstrução, positividade de reflexão e não trivialidade
- Renormalização e limite contínuo
- Espectro, clustering e gap de massa

### COMP — Computação e formalização
- Lean, Mathlib, elaboração e identidade definicional
- Aritmética racional e intervalar com erros explícitos
- Busca de lemas por tipo e assinatura semântica
- Grafos de dependência, proveniência e versões
- SMT/ATP com reconstrução verificável; limites de decidibilidade
- Testes adversariais, reprodução e auditoria de axiomas

## 21 métodos de descoberta e demonstração
- **M01 Inversão do objetivo:** Extrair condições necessárias e suficientes distintas; nunca inferir a premissa da conclusão sem equivalência.
- **M02 Lema intermediário:** Propor P→G e demonstrar separadamente P e a ponte; minimizar hipótese.
- **M03 Decomposição exaustiva:** Particionar domínio e provar cobertura integral, inclusive fronteiras.
- **M04 Construção explícita:** Entregar testemunha tipada, provar pertencimento e propriedade requerida.
- **M05 Obstrução e contradição:** Derivar impossibilidade de uma hipótese exata; refutação da rota não refuta alvo.
- **M06 Invariante:** Definir quantidade e provar conservação ou transformação sob operações.
- **M07 Coerção e estabilidade:** Estabelecer desigualdade com constante, domínio e dependências exatos.
- **M08 Absorção:** Provar controle dos termos de erro com parâmetro admissível; não pressupor pequenoza.
- **M09 Compactação:** Demonstrar topologia, limites subsequenciais, identificação do limite e passagem das propriedades.
- **M10 Uniformização:** Trocar ordem de quantificadores apenas mediante teorema; testar perda de uniformidade.
- **M11 Indução/descida:** Provar base, passo e medida bem fundada; impedir regressão circular.
- **M12 Contração:** Demonstrar recorrência real, fator e piso; piso positivo não implica zero.
- **M13 Dualidade:** Construir correspondência e provar identidade de emparelhamento, domínio e reflexividade quando necessárias.
- **M14 Transferência:** Especificar mapa, preservação e ponte; rejeitar analogia sem teorema.
- **M15 Contraexemplo dirigido:** Procurar modelo que viola uma inferência universal; classificar contraexemplo exato ou heurístico.
- **M16 Computação exata:** Usar frações e intervalos certificados; distinguir busca finita e quantificação infinita.
- **M17 Mudança de representação:** Provar equivalência ou implicação entre formulações, conservar o alvo original.
- **M18 Recombinação transversal:** Recuperar prova por assinatura e dependências, não por coincidência de nomes.
- **M19 Síntese de prova:** Compor termos de prova e descarregar premissas; nunca usar etiqueta como evidência.
- **M20 Prova direta alternativa:** Permitir contornar todas as obrigações históricas que não são necessárias à nova rota.
- **M21 Revisão e formalização:** Produzir argumento completo, pontos frágeis e candidato Lean; exigir auditoria real para certificar.

## Carga operacional
### RH — DN → 0 ou rota fiel alternativa
- **RH1 (M18):** Recuperar e comparar DN, BDDistSq, integrable_residual, rh_iff_DN e B10; distinguir rotas históricas. Entrega: Inventário de enunciados e dependências exatas.
- **RH2 (M04):** Construir coeficientes c_N com energia residual controlada, separando cauda, truncamento e intervalo singular. Entrega: Família explícita e estimativa uniforme demonstrada.
- **RH3 (M10):** Derivar E_N ≤ ε para todo ε>0 ou outra condição suficiente sem RH. Entrega: Quantificadores completos e prova; se falhar, primeiro passo aberto.
- **RH4 (M12):** Testar pisos positivos, limites logarítmicos e recorrências em modelos adversariais. Entrega: Prova de contração genuína ou obstrução.

### Beal — Exclusão primitiva universal; distinguir residual e conjectura
- **BE1 (M17):** Comparar residual antigo, final e descida incondicional; revisar B2/B8 e hipóteses exatas, inclusive casos triviais. Entrega: Mapa de implicações e escopo das pontes.
- **BE2 (M03):** Particionar expoentes por gcd, paridade, valorações e congruências; provar cobertura dos casos. Entrega: Famílias residuais explícitas, sem extrapolação finita.
- **BE3 (M02):** Construir curvas de Frey genuínas, discriminação, modelo minimal, condutor, representação e redução de nível quando aplicáveis. Entrega: Lemas modulares com hipóteses verificadas.
- **BE4 (M11):** Buscar exclusão residual independente ou via descida bem fundada. Entrega: Prova universal ou obstrução identificada.

### NS — Regularidade global genuína ou solução de refutação fiel
- **NS1 (M17):** Auditar modeloGenuino, condição inicial, energia e critério de blow-up. Entrega: Tipo exato e ligação com o enunciado.
- **NS2 (M07):** Derivar desigualdade de enstrofia com pressão, estiramento, difusão e constantes de escala. Entrega: Estimativa uniforme sem assumir regularidade final.
- **NS3 (M08):** Investigar absorção de termos críticos, distinguir dados pequenos e gerais. Entrega: Condição demonstrada ou contraexemplo.
- **NS4 (M09):** Provar continuação além do horizonte potencial de singularidade, ou rota alternativa fiel. Entrega: Teorema de continuação aplicado com hipóteses satisfeitas.

### PNP — Separação P≠NP no modelo genuíno
- **PN1 (M17):** Fixar máquina, representação, tempo e reduções; verificar CookLevin e modeloGenuino. Entrega: Equivalência com definição oficial.
- **PN2 (M10):** Investigar limites inferiores com quantificadores sobre todos os algoritmos polinomiais. Entrega: Limite universal ou lacuna explicitada.
- **PN3 (M15):** Testar barreiras de relativização, provas naturais e algebrização; distinguir circuitos restritos. Entrega: Contraexemplos ou hipóteses adicionais identificadas.
- **PN4 (M04):** Construir linguagem separadora ou prova alternativa rigorosa de P≠NP. Entrega: Linguagem em NP e exclusão de P demonstradas.

### Hodge — Classes de Hodge racionais geradas por ciclos algébricos
- **HO1 (M04):** Construir objetos genuínos e fixar analitificação, decomposição de Hodge e mapa de classes de ciclos. Entrega: L3 fiel, sem modelos degenerados.
- **HO2 (M03):** Recuperar casos conhecidos e distinguir codimensões intermediárias. Entrega: Domínio restante exato.
- **HO3 (M13):** Investigar geração, correspondências, dualidade e functorialidade com hipóteses explícitas. Entrega: Lemas sobre as classes genuínas.
- **HO4 (M04):** Provar que cada classe exigida admite combinação racional de ciclos. Entrega: Testemunha universal ou lacuna aberta.

### BSD — Igualdade dos postos; fórmula refinada como obrigação ampliada separada
- **BS1 (M17):** Fixar curva elíptica, função L, posto analítico e algébrico; verificar L4. Entrega: Enunciados genuínos e escopo.
- **BS2 (M03):** Separar resultados de posto baixo e curvas particulares, incluindo E32. Entrega: Cobertura exata e casos restantes.
- **BS3 (M02):** Investigar Selmer, Galois, funções L e as duas desigualdades de posto. Entrega: Duas provas ou lacunas independentes.
- **BS4 (M19):** Tratar coeficiente líder, regulador, períodos, Tamagawa, torção e Sha quando exigidos pelo alvo refinado. Entrega: Fórmula refinada sem confundir com igualdade de postos.

### YM — Teoria quântica genuína 4D não trivial com gap positivo
- **YM1 (M04):** Construir grupo compacto simples e modelo de calibre genuíno; excluir soluções gaussianas ou vazias. Entrega: L5 e não trivialidade.
- **YM2 (M02):** Construir medidas e demonstrar axiomas OS, positividade e reconstrução. Entrega: Teoremas genuínos de existência.
- **YM3 (M09):** Controlar renormalização e limite contínuo com estimativas uniformes. Entrega: Limite 4D e propriedades preservadas.
- **YM4 (M07):** Provar clustering/gap positivo no limite e relação espectral exata. Entrega: Gap positivo independente do regulador.

## MCNF e integração transversal
- **MC01 (FND/M17):** Reconstruir classes MCNF e operadores tipados; preservar distinção entre ausência de evidência e falsidade.
- **MC02 (FND/M15):** Formalizar transições e leis com hipóteses explícitas; construir modelos e contraexemplos.
- **MC03 (COMP/M18):** Integrar novos resultados de branches por hash, tipo, imports e dependências.
- **MC04 (COMP/M21):** Auditar falhas de modeloGenuino, tipos de universos e auditor terminal antes de promover resultados.
- **MC05 (COMP/M19):** Construir motor de recuperação e teste de lemas, preservando alternativas e orçamentos.
- **MC06 (COMP/M21):** Transformar descobertas em provas Lean e relatórios reproduzíveis, sem depender de aceitação externa para pesquisar.

## Contrato de execução
A direção deve distribuir tarefas aos agentes por competência, recuperar
resultados relevantes, intervir em lacunas materiais e recompor as provas.
Para cada tentativa: declarar alvo, hipóteses, construção, inferências,
dependências, prova candidata, contraexemplos, escopo e primeiro ponto aberto.
A busca é limitada por orçamento e deve registrar insucessos. Os resultados
parciais não promovem portões terminais. O auditor independente continua
responsável pela certificação. O nome de uma área não é uma prova de competência.

```sh
node atk-kernel/mcnf/shanti_director.mjs mathematics
node atk-kernel/mcnf/shanti_director.mjs workload all
node atk-kernel/mcnf/shanti_director.mjs workload RH
node atk-kernel/mcnf/shanti_director.mjs workload MCNF
```
O gerador de carga foi executado no runtime JS, conferindo 34 IDs únicos,
referências aos métodos, áreas e filtro por linha. CLI Node, execução de
workers e Lean não realizados. Não houve mudança de status terminal.
