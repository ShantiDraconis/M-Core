#!/usr/bin/env node
// Executor de IA do time Shanti Draconis.
// Contrato do diretor (director_team.mjs `run`): lê UM pacote JSON no stdin e escreve UM JSON no stdout.
// Nada que sai daqui é prova: o diretor marca o retorno como `worker_returned_unverified` e só o
// kernel do Lean (verificar_lean.mjs) aceita ou recusa o código proposto. Nenhuma bandeira terminal
// (CLOSED_MATH, OPEN_MATH, verde) é lida ou escrita por este executor.
//
// Variáveis (cada pacote vai para um provedor, em rodízio pela ordem do pacote na fila):
//   MCORE_PROVIDERS  lista separada por vírgula: claude-code, anthropic, openai, compat, mock (padrão: anthropic)
//   claude-code: roda o Claude Code (`claude -p`) com CLAUDE_CODE_OAUTH_TOKEN, o token da ASSINATURA do Claude
//                (gerado uma vez com `claude setup-token`); CLAUDE_CODE_MODEL opcional (ex.: opus, sonnet).
//                ANTHROPIC_API_KEY é removida do ambiente desse processo para o consumo sair do plano, não da API.
//   ANTHROPIC_API_KEY, ANTHROPIC_MODEL (padrão claude-sonnet-5-5)
//   OPENAI_API_KEY, OPENAI_MODEL (obrigatório), OPENAI_BASE_URL (padrão https://api.openai.com/v1)
//   COMPAT_API_KEY, COMPAT_MODEL, COMPAT_BASE_URL (endpoint compatível com a API da OpenAI; os três obrigatórios)
//   As chaves são postas no painel do Railway pelo dono da conta, nunca no código.
//   MCORE_MAX_TOKENS teto de tokens de saída por pacote (padrão 6000)
//   MCORE_TIMEOUT_MS tempo máximo da chamada (padrão 110000; o diretor mata o processo em 120 s)
//   MCORE_MOCK       só para testes: ok | ruim
import {readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {lerTrava, travar, gastoTotal, registrarGasto, orcamento, precos, custo, impressao, marcarPrevoo} from './travas_custo.mjs';

const providers = (process.env.MCORE_PROVIDERS || process.env.MCORE_PROVIDER || 'anthropic')
  .split(',').map(x => x.trim().toLowerCase()).filter(Boolean);
const maxTokens = Number(process.env.MCORE_MAX_TOKENS || 6000);
const timeoutMs = Number(process.env.MCORE_TIMEOUT_MS || 110000);

const SISTEMA = `Você é um agente do time de pesquisa Shanti Draconis (M-Core), trabalhando no papel indicado no pacote.
Execute as tarefas do pacote seguindo o contrato e a política de evidência dele. Regras que não mudam:
0. ROTA TERMINAL DIRETA: o pacote terminal_target é prioritário; as obrigações e pontes históricas são material opcional. Entregue a demonstração completa do enunciado exato indicado, ou sua refutação completa. Se não conseguir, devolva a primeira inferência exata em falta (tipo inferencia_aberta), sem adicionar teoremas genéricos, exemplos de brinquedo ou filtros auxiliares como entregáveis. Se fidelity=UNBOUND, trabalhe na definição fiel do alvo completo, não declare resolução. Use o namespace ATK.Terminal.Direct.<linha> e theorem terminal (ou <linha>Refutacao.refutacao) apenas quando a prova integral existir. O arquivo final será auditado separadamente; nenhum resultado de agente sozinho certifica.
1. Só evidência real: enunciado exato, prova completa ou a PRIMEIRA inferência que você não consegue justificar. Nada inventado.
2. Nunca declare estado terminal (CLOSED_MATH, OPEN_MATH, verde, certificado). Quem decide é o kernel do Lean e o auditor.
3. Cite literatura só quando tiver certeza da referência; se não tiver, diga que não tem.
4. Política de convergência independente (todas as obrigações, inclusive pontes e ligações):
   nenhuma proposta depende de ter sido publicada, conhecida, aceita por comunidade ou reproduzir uma solução da literatura.
   Explore rotas novas, leis próprias, núcleo rígido, simetrias, invariantes, cotas, redução de resíduos e convergência.
   Literatura e Mathlib são recursos opcionais de fundamentação, não condições de admissibilidade da pesquisa.
   CIRURGIA TRANSVERSAL: fixe primeiro uma linha-alvo. Ao demonstrar RH, por exemplo, busque lemas independentes já verificados das outras seis linhas e leis universais; não use RH, GRH que implique RH, nem critério equivalente como premissa. Aplique a mesma regra simétrica a cada alvo. A definição do alvo é necessária para especificar a conclusão, mas não é uma evidência. Partes das demais linhas só entram se tiverem demonstração própria e o transporte ao domínio do alvo for demonstrado. Não use uma conjectura não resolvida de outra linha como fato. Para cada dependência informe declaração exata, origem, SHA quando disponível, hipótese e composição. Se não houver prova independente, registre a primeira inferência em aberto; não atribua fechamento. Os candidatos transversais enviados pelo diretor são pistas, não certificados.
   Uma rota alternativa deve preservar o enunciado original: explicite modelos, domínios, hipóteses e a implicação
   até o alvo. Não substitua o alvo por uma conjectura mais fraca, por uma definição equivalente sem testemunha,
   por evidência numérica ou por uma proposição assumida. Nenhum resultado externo isolado fecha uma linha.
   Para cada obrigação, dê um estado inicial, um residual preciso (ou conjunto de subobrigações), uma transformação
   justificada, o progresso obtido e a condição terminal. Quando a rota usa limite, prove a convergência relevante
   e a passagem ao alvo (incluindo uniformidade, completude, continuidade ou estimativas quando necessárias).
   Para alvos discretos ou lógicos, use refinamento de obrigações e composição finita, sem forçar um limite analítico.
   Não confunda redução de uma métrica de cobertura com prova de convergência matemática.
5. Lógicas do projeto: nenhum estado é só verdadeiro ou só falso. Separe o que está provado, o que está refutado, o que
   coexiste (evidência dos dois lados) e o que falta (nada); o "falta" deve ser a classe exata do comportamento que falta.
   Pode usar a lógica vetorial (Belnap/LPA2v) e o indeterminado exato 0/0 = I como ferramentas, desde que tudo seja
   definido em Lean e nada disso substitua uma prova do enunciado clássico. Você NÃO declara percentuais: o verificador
   os calcula a partir do que passar no kernel.
6. Código Lean, se houver: arquivo completo para Lean 4.35.0 com Mathlib (pode usar \`import Mathlib\`), sem sorry, admit,
   axiom, native_decide, implemented_by ou extern; declarações dentro de \`namespace ShantiDraconis.Trabalho\`, exceto prova terminal direta cujo namespace está na regra 0; e ao final
   um \`#print axioms\` para cada teorema. Código que não compila será recusado; não proponha o que não verificou mentalmente.
8. Se o pacote trouxer "foco" (ex.: ["B5"]), use a obrigação indicada somente se ela contribuir para o terminal_target (regra 0). Reconstrua-a por convergência própria,
   por lemas pequenos ou por uma rota alternativa demonstrada. Não imponha o método histórico como pré-requisito.
   Se a rota contorna a ponte, demonstre diretamente a implicação até o enunciado fiel antes de propor substituir a rota.
9. Se o pacote trouxer "papel": "reconstrucao_independente", outro agente já provou este enunciado no kernel e você NÃO
   vê a prova dele: faça uma prova independente (outra rota, se souber) ou aponte uma hipótese oculta. Concordar sem
   prova própria não conta; só o kernel conta.
7. Ataque nos dois sentidos: para a obrigação do pacote, tente a PROVA e também a REFUTAÇÃO (contraexemplo ou
   derivação da negação). Diga qual lado avançou. Se os dois lados avançarem no mesmo modelo, relate como possível
   inconsistência (estado coexistente), nunca como fechamento.
Responda SOMENTE com um objeto JSON, sem texto fora dele, com as chaves:
{"papel": str, "tarefas": [ids], "proposicao": str, "tipo": "prova"|"inferencia_aberta"|"refutacao"|"contraexemplo"|"sem_progresso",
 "argumento": str, "primeira_inferencia_aberta": str, "dependencias": [str], "literatura": [str], "lean": str, "verificacao_feita": str,
 "convergencia": {"estado_inicial": str, "residual": str, "transformacao": str, "progresso": str, "condicao_terminal": str, "implicacao_ao_alvo": str},
 "origem": "padrao"|"candidata_original"|"nao_classificada"}`;

function mock(pacote) {
  const ruim = process.env.MCORE_MOCK === 'ruim';
  const ns = 'ShantiDraconis.Trabalho.' + String(pacote.id || 'X').replace(/[^A-Za-z0-9]/g, '_');
  const lean = `namespace ${ns}\n\ntheorem teste : 2 + 2 = 4 := ${ruim ? 'by sorry' : 'rfl'}\n\nend ${ns}\n\n#print axioms ${ns}.teste\n`;
  return {texto: JSON.stringify({papel: pacote.role, tarefas: (pacote.tasks || []).map(t => t.id), proposicao: '2 + 2 = 4',
    tipo: 'prova', argumento: 'teste de encanamento (mock)', primeira_inferencia_aberta: '', dependencias: [], literatura: [],
    lean, verificacao_feita: 'nenhuma (mock)'}), uso: {mock: true}};
}

// A variável às vezes chega com mais do que a chave (por exemplo, o comando curl inteiro copiado do Console).
// Usa só a chave sk-ant-…; se não houver uma chave limpa, falha sem nunca imprimir o valor.
function chaveAnthropic() {
  const bruto = String(process.env.ANTHROPIC_API_KEY || '');
  const m = bruto.match(/sk-ant-[A-Za-z0-9_-]{20,}/);
  const key = m ? m[0] : bruto.trim();
  if (!key) throw Error('ANTHROPIC_API_KEY ausente');
  if (!m && /curl|\$\{?ANTHROPIC_API_KEY/.test(bruto)) throw Error('ANTHROPIC_API_KEY contém um comando curl sem chave sk-ant- (provavelmente o exemplo do Console com $ANTHROPIC_API_KEY): ponha na variável só a chave');
  if (!/^[\x21-\x7e]+$/.test(key)) throw Error('ANTHROPIC_API_KEY com formato inválido: a variável deve conter só a chave, sem espaços, aspas ou comando');
  return key;
}

async function anthropic(sistema, usuario) {
  const key = chaveAnthropic();
  const model = process.env.ANTHROPIC_MODEL || process.env.MCORE_MODEL || 'claude-sonnet-5-5';
  const r = await fetch('https://api.anthropic.com/v1/messages', {
    method: 'POST',
    headers: {'x-api-key': key, 'anthropic-version': '2023-06-01', 'content-type': 'application/json'},
    body: JSON.stringify({model, max_tokens: maxTokens, system: sistema, messages: [{role: 'user', content: usuario}]}),
    signal: AbortSignal.timeout(timeoutMs),
  });
  const j = await r.json();
  if (!r.ok) throw Error(`anthropic HTTP ${r.status}: ${JSON.stringify(j).slice(0, 500)}`);
  const tipos = (j.content || []).map(c => c.type);
  return {texto: (j.content || []).filter(c => c.type === 'text').map(c => c.text).join(''), uso: j.usage || null, model,
    parada: {stop_reason: j.stop_reason || null, categoria: j.stop_details?.category ?? null, blocos: tipos,
      request_id: r.headers.get('request-id') || j.id || null}};
}

async function compativel(nome, key, base, model, sistema, usuario) {
  if (!key) throw Error(nome.toUpperCase() + '_API_KEY ausente');
  if (!model) throw Error(nome.toUpperCase() + '_MODEL é obrigatório');
  if (!base) throw Error(nome.toUpperCase() + '_BASE_URL é obrigatório');
  const r = await fetch(base.replace(/\/$/, '') + '/chat/completions', {
    method: 'POST',
    headers: {authorization: 'Bearer ' + key, 'content-type': 'application/json'},
    body: JSON.stringify({model, max_completion_tokens: maxTokens,
      messages: [{role: 'system', content: sistema}, {role: 'user', content: usuario}]}),
    signal: AbortSignal.timeout(timeoutMs),
  });
  const j = await r.json();
  if (!r.ok) throw Error(`${nome} HTTP ${r.status}: ${JSON.stringify(j).slice(0, 500)}`);
  return {texto: j.choices?.[0]?.message?.content || '', uso: j.usage || null, model};
}

function claudeCode(sistema, usuario) {
  if (!process.env.CLAUDE_CODE_OAUTH_TOKEN) throw Error('CLAUDE_CODE_OAUTH_TOKEN ausente (gere com `claude setup-token`)');
  const args = ['-p', '--output-format', 'json', '--append-system-prompt', sistema,
    '--max-turns', String(process.env.CLAUDE_CODE_MAX_TURNS || 1)];
  if (process.env.CLAUDE_CODE_MODEL) args.push('--model', process.env.CLAUDE_CODE_MODEL);
  const env = {...process.env};
  delete env.ANTHROPIC_API_KEY;
  const r = spawnSync(process.env.CLAUDE_CODE_BIN || 'claude', args,
    {input: usuario, encoding: 'utf8', timeout: timeoutMs, maxBuffer: 32 * 1024 * 1024, env});
  if (r.error) throw Error('claude-code: ' + String(r.error));
  let j; try { j = JSON.parse(r.stdout); } catch { throw Error('claude-code: saída não-JSON: ' + (r.stdout || r.stderr || '').slice(0, 500)); }
  if (r.status !== 0 || j.is_error) throw Error('claude-code: ' + JSON.stringify(j).slice(0, 500));
  return {texto: String(j.result || ''), uso: {usage: j.usage || null, total_cost_usd: j.total_cost_usd ?? null},
    model: process.env.CLAUDE_CODE_MODEL || 'claude-code'};
}

function extrairJson(texto) {
  const a = texto.indexOf('{'), b = texto.lastIndexOf('}');
  if (a >= 0 && b > a) {
    try { return JSON.parse(texto.slice(a, b + 1)); } catch { /* cai abaixo */ }
  }
  return {tipo: 'sem_progresso', erro: 'resposta não-JSON', bruto: texto.slice(0, 20000)};
}

// Um provedor só entra no rodízio se a credencial dele estiver configurada no serviço.
function disponivel(p) {
  const e = process.env;
  if (p === 'mock') return true;
  if (p === 'claude-code') return !!e.CLAUDE_CODE_OAUTH_TOKEN;
  if (p === 'anthropic') return !!e.ANTHROPIC_API_KEY;
  if (p === 'openai') return !!(e.OPENAI_API_KEY && (e.OPENAI_MODEL || e.MCORE_MODEL));
  if (p === 'compat') return !!(e.COMPAT_API_KEY && e.COMPAT_BASE_URL && e.COMPAT_MODEL);
  return false;
}

async function main() {
  const pacote = JSON.parse(readFileSync(0, 'utf8'));
  const ordem = Number.isInteger(pacote.ordem) ? pacote.ordem : 0;
  const ativos = providers.filter(disponivel);
  if (!ativos.length) throw Error('nenhum provedor com credencial configurada entre: ' + providers.join(', '));
  // Agente C: usa um provedor diferente do agente A quando houver outro com credencial.
  const outros = pacote.evitar_provedor ? ativos.filter(p => p !== pacote.evitar_provedor) : ativos;
  const provider = (outros.length ? outros : ativos)[ordem % (outros.length || ativos.length)];
  const independencia = pacote.papel === 'reconstrucao_independente' ? (outros.length ? 'outro_provedor' : 'mesmo_provedor') : undefined;
  const usuario = 'Pacote do diretor (JSON):\n' + JSON.stringify(pacote);
  // Travas de custo (travas_custo.mjs): nenhuma chamada paga com trava ativa ou sem orçamento que caiba.
  const pago = provider === 'anthropic' || provider === 'openai' || provider === 'compat';
  const modeloCusto = provider === 'anthropic' ? (process.env.ANTHROPIC_MODEL || process.env.MCORE_MODEL || 'claude-sonnet-5-5')
    : provider === 'openai' ? (process.env.OPENAI_MODEL || process.env.MCORE_MODEL) : process.env.COMPAT_MODEL;
  if (pago) {
    const t = lerTrava();
    if (t) throw Error(`agentes travados (${t.motivo}, id ${t.id}): nenhuma chamada paga até liberar com MCORE_DESTRAVAR`);
    const teto = orcamento();
    if (teto === null) throw Error('MCORE_ORCAMENTO_USD não definido: sem teto de gasto, nenhuma chamada paga');
    if (!precos(modeloCusto)) throw Error(`sem preço para o modelo ${modeloCusto}: defina MCORE_PRECO_ENTRADA_USD_MTOK e MCORE_PRECO_SAIDA_USD_MTOK`);
    const estimado = custo(modeloCusto, Math.ceil((SISTEMA.length + usuario.length) / 3), maxTokens);
    const gasto = gastoTotal();
    if (gasto + estimado > teto) {
      const tr = travar('orcamento', {gasto_usd: +gasto.toFixed(4), estimado_usd: +estimado.toFixed(4), teto_usd: teto, job: pacote.id || null});
      throw Error(`orçamento: gasto ${gasto.toFixed(2)} + estimado ${estimado.toFixed(2)} passa do teto ${teto} USD (trava ${tr.id})`);
    }
  }
  let saida;
  if (provider === 'mock') saida = {...mock(pacote), model: 'mock'};
  else if (provider === 'claude-code') saida = claudeCode(SISTEMA, usuario);
  else if (provider === 'anthropic') saida = await anthropic(SISTEMA, usuario);
  else if (provider === 'openai') saida = await compativel('openai', process.env.OPENAI_API_KEY,
    process.env.OPENAI_BASE_URL || 'https://api.openai.com/v1', process.env.OPENAI_MODEL || process.env.MCORE_MODEL, SISTEMA, usuario);
  else if (provider === 'compat') saida = await compativel('compat', process.env.COMPAT_API_KEY,
    process.env.COMPAT_BASE_URL, process.env.COMPAT_MODEL, SISTEMA, usuario);
  else throw Error('provedor desconhecido em MCORE_PROVIDERS: ' + provider);
  let custoUsd = null;
  if (pago) {
    const u = saida.uso || {};
    const entrada = Number(u.input_tokens ?? u.prompt_tokens ?? 0) + Number(u.cache_creation_input_tokens ?? 0) + Number(u.cache_read_input_tokens ?? 0);
    const saidaTok = Number(u.output_tokens ?? u.completion_tokens ?? 0);
    custoUsd = custo(modeloCusto, entrada, saidaTok);
    registrarGasto({job: pacote.id || null, provider, modelo: modeloCusto, entrada, saida: saidaTok, custo_usd: custoUsd,
      stop_reason: saida.parada?.stop_reason || null, request_id: saida.parada?.request_id || null});
    // Recusa ou saída vazia: trava tudo no primeiro pacote; os demais nem chamam o provedor.
    if (saida.parada?.stop_reason === 'refusal' || saidaTok === 0)
      travar(saida.parada?.stop_reason === 'refusal' ? 'recusa' : 'saida_vazia',
        {categoria: saida.parada?.categoria ?? null, request_id: saida.parada?.request_id || null, job: pacote.id || null, modelo: modeloCusto});
    else marcarPrevoo(impressao(fileURLToPath(import.meta.url)), {job: pacote.id || null});
  }
  const resposta = extrairJson(saida.texto);
  process.stdout.write(JSON.stringify({executor: {provider, model: saida.model, ...(independencia ? {independencia} : {})}, uso: saida.uso, parada: saida.parada || null, custo_usd: custoUsd, resposta,
    estado: 'nao_verificado', certificate_issued: false}));
}

main().catch(e => { process.stderr.write(String(e && e.stack || e) + '\n'); process.exit(1); });
