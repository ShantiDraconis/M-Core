# Agentes de investigação matemática — complementar a agentes_equipe.py

Base b4e20ac62533ac7e31371354d9cae7030a59d357. O coordenador existente permanece intacto. Este módulo oferece 30 contratos
de trabalho e 210 tarefas para as sete linhas, sem iniciar processos de IA.
O executor humano ou runtime conectado recebe um pacote de trabalho. Nenhum
resultado sintético ou parecer de agente é prova. Revisão interna não é revisão
externa por pares. A prova não precisa ser fornecida pelo usuário: o demonstrador
pode construí-la, e o formalizador pode submetê-la como candidata.

## Regras
Pesquisa aberta sem exigir prova prévia; certificação estrita. Cada tentativa
registra alvo, versão, hipótese, derivação, dependência e primeiro ponto aberto.
O juiz devolve 0/1/2 por requisito com justificativa. QDC textual é triagem, não
decisão semântica. Rotas suficientes alternativas não precisam resolver produtores
históricos abandonados. Revisores independentes não podem aprovar o próprio
trabalho. O pacote deve ligar cada parecer ao mesmo artefato, alvo e dependências.
A validação de pacote só confere estrutura; não autentica pessoas nem verifica
hashes contra arquivos. Mesmo um pacote completo não emite certificado.
O auditor terminal existente continua sendo responsável pelo status; para
refutação usar o portão negativo correspondente, não promover CLOSED_MATH.

## Contratos
- **coordenador:** Distribuir tarefas e registrar tentativas; nunca declarar resultado.
- **lacunas:** Formalizar cada lacuna como proposição tipada, com domínio, hipóteses e dependências explícitas.
- **propositor:** Propor rotas suficientes alternativas com justificativa e condições de transferência.
- **pontes:** Demonstrar P→C ou equivalência, sem assumir C; distinguir ponte e premissa.
- **modelos:** Construir objetos genuínos e ligações; registrar lacunas reais sem substitutos triviais.
- **demonstrador:** Construir argumento matemático material; se falhar, registrar a primeira inferência não demonstrada.
- **adversario:** Buscar contraexemplos, circularidade, erros de escala, limites e quantificadores.
- **formalizador:** Escrever prova Lean da derivação, reportar compilação somente se realmente executada.
- **fechador_produtor:** Compor evidência P e ponte P→C, ou aceitar prova direta de C; manter pendente se faltar evidência.
- **fechador_prova:** Integrar demonstração e dependências, preparar candidato terminal exato sem marcar status.
- **revisor_a:** Revisar cada inferência e dependência de modo independente do autor.
- **revisor_b:** Revisar fidelidade, generalidade e hipóteses sem reutilizar o parecer A.
- **jornal:** Editor interno: preparar artigo, fontes, histórico, pareceres e correções; não simular aceitação externa.
- **reprodutor:** Reexecutar testes e compilação em ambiente limpo, registrar logs e limitações.
- **auditor:** Encaminhar candidato completo ao auditor terminal existente; não emitir FINAL_ROOT por conta própria.
- **arquivista:** Preservar rotas refutadas, supersedidas e fontes versionadas.

## Juízes
- **enunciadoFixado:** Fixar alvo exato, versão e tipo elaborado; hash textual não basta.
- **semHipoteses:** Examinar hipóteses extras não descarregadas, preservando os quantificadores do alvo.
- **quantificadores:** Comparar escopos e tipos elaborados; QDC sintático é triagem, não equivalência lógica.
- **dominio:** Checar objetos genuínos, medida, fronteiras, integrabilidade e condições laterais.
- **dependenciasProvadas:** Auditar dependências transitivas efetivamente utilizadas, não todas as rotas históricas.
- **semCircularidade:** Verificar DAG de provas e hipóteses equivalentes ao alvo; imports sozinhos não bastam.
- **teoremaDeclarado:** Localizar declaração qualificada e artefato exato.
- **compila:** Exigir execução Lean real com toolchain e dependências fixadas, código de saída e log.
- **axiomasPadrao:** Auditar collectAxioms transitivo e lista permitida.
- **semSorryAxiom:** Excluir sorryAx e axiomas não autorizados nas dependências; scanner é auxiliar.
- **tipoOficial:** Comparar tipo elaborado com alvo fixo ou demonstrar equivalência fiel.
- **ligacaoFechada:** Demonstrar correspondência com objetos genuínos; rejeitar modelos vazios.
- **fidelidadeSemantica:** Revisar matematicamente o enunciado original e o alcance; separar BSD posto e refinado.
- **auditorRecalculou:** Verificar execução fresca, hashes de fontes, dependências e logs; não confiar em TSV antigo.

## Linhas
- **RH:** Construir coeficientes explícitos com residualSq→0; usar integrable_residual, DN_antitone e rh_iff_DN; testar cauda sem assumir RH.
- **Beal:** Excluir casos primitivos residuais; B2/B8, coprimalidade, congruências e valorações; separar casos finitos de universalidade.
- **NS:** Estimar enstrofia genuína até horizonte finito com absorção e escala corretas; tratar continuação independentemente.
- **PNP:** Construir separação NP\P com limite inferior universal sobre máquinas; distinguir circuitos restritos.
- **Hodge:** Construir ciclos algébricos geradores das classes racionais genuínas; explicitar mapa de ciclos e ligação L3.
- **BSD:** Atacar desigualdades de posto e fórmula refinada separadamente; curvas genuínas, O6/O7 e L4.
- **YM:** Construir limite contínuo 4D não trivial, correspondência genuína e gap positivo; rejeitar modelos gaussianos ou apenas finitos.

## Execução
```sh
cd atk-kernel
node mcnf/agentes_pesquisa.mjs plan
node mcnf/agentes_pesquisa.mjs job RH:demonstrador
node mcnf/agentes_pesquisa.mjs job RH:juiz.quantificadores
node mcnf/agentes_pesquisa.mjs packet candidato.json
```
A fila inicial e oito testes estruturais foram calculados no runtime JavaScript
usando as funções do módulo. CLI Node e Lean não executados. Não há lançamento
automático de workers, CI, publicação, tag, DOI ou alteração dos portões.
