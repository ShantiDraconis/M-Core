#!/usr/bin/env node
// Executor de IA do time Shanti Draconis.
// Contrato do diretor (director_team.mjs `run`): lê UM pacote JSON no stdin e escreve UM JSON no stdout.
// Nada que sai daqui é prova: o diretor marca o retorno como `worker_returned_unverified` e só o
// kernel do Lean (verificar_lean.mjs) aceita ou recusa o código proposto. Nenhuma bandeira terminal
// (CLOSED_MATH, OPEN_MATH, verde) é lida ou escrita por este executor.
//
// Variáveis:
//   MCORE_PROVIDER   anthropic (padrão) | openai | mock
//   MCORE_MODEL      modelo; padrão claude-sonnet-5-5 para anthropic; obrigatório para openai
//   ANTHROPIC_API_KEY / OPENAI_API_KEY   chave do provedor (definida no painel do Railway, nunca no código)
//   OPENAI_BASE_URL  endpoint compatível com a API da OpenAI (padrão https://api.openai.com/v1)
//   MCORE_MAX_TOKENS teto de tokens de saída por tarefa (padrão 6000)
//   MCORE_TIMEOUT_MS tempo máximo da chamada (padrão 110000; o diretor mata o processo em 120 s)
//   MCORE_MOCK       só para testes: ok | ruim
import {readFileSync} from 'node:fs';

const provider = (process.env.MCORE_PROVIDER || 'anthropic').toLowerCase();
const model = process.env.MCORE_MODEL || (provider === 'anthropic' ? 'claude-sonnet-5-5' : provider === 'mock' ? 'mock' : '');
const maxTokens = Number(process.env.MCORE_MAX_TOKENS || 6000);
const timeoutMs = Number(process.env.MCORE_TIMEOUT_MS || 110000);

const SISTEMA = `Você é um agente do time de pesquisa Shanti Draconis (M-Core), trabalhando no papel indicado no pacote.
Execute as tarefas do pacote seguindo o contrato e a política de evidência dele. Regras que não mudam:
1. Só evidência real: enunciado exato, prova completa ou a PRIMEIRA inferência que você não consegue justificar. Nada inventado.
2. Nunca declare estado terminal (CLOSED_MATH, OPEN_MATH, verde, certificado). Quem decide é o kernel do Lean e o auditor.
3. Cite literatura só quando tiver certeza da referência; se não tiver, diga que não tem.
4. Prefira formalizar lemas já conhecidos da literatura que estejam no caminho das tarefas: pequenos, um por arquivo.
5. Código Lean, se houver: arquivo completo para Lean 4.35.0 com Mathlib (pode usar \`import Mathlib\`), sem sorry, admit,
   axiom, native_decide, implemented_by ou extern; declarações dentro de \`namespace ShantiDraconis.Trabalho\`; e ao final
   um \`#print axioms\` para cada teorema. Código que não compila será recusado; não proponha o que não verificou mentalmente.
Responda SOMENTE com um objeto JSON, sem texto fora dele, com as chaves:
{"papel": str, "tarefas": [ids], "proposicao": str, "tipo": "prova"|"inferencia_aberta"|"refutacao"|"contraexemplo"|"sem_progresso",
 "argumento": str, "primeira_inferencia_aberta": str, "dependencias": [str], "literatura": [str], "lean": str, "verificacao_feita": str}`;

function mock(pacote) {
  const ruim = process.env.MCORE_MOCK === 'ruim';
  const ns = 'ShantiDraconis.Trabalho.' + String(pacote.id || 'X').replace(/[^A-Za-z0-9]/g, '_');
  const lean = `namespace ${ns}\n\ntheorem teste : 2 + 2 = 4 := ${ruim ? 'by sorry' : 'rfl'}\n\nend ${ns}\n\n#print axioms ${ns}.teste\n`;
  return {texto: JSON.stringify({papel: pacote.role, tarefas: (pacote.tasks || []).map(t => t.id), proposicao: '2 + 2 = 4',
    tipo: 'prova', argumento: 'teste de encanamento (mock)', primeira_inferencia_aberta: '', dependencias: [], literatura: [],
    lean, verificacao_feita: 'nenhuma (mock)'}), uso: {mock: true}};
}

async function anthropic(sistema, usuario) {
  const key = process.env.ANTHROPIC_API_KEY;
  if (!key) throw Error('ANTHROPIC_API_KEY ausente');
  const r = await fetch('https://api.anthropic.com/v1/messages', {
    method: 'POST',
    headers: {'x-api-key': key, 'anthropic-version': '2023-06-01', 'content-type': 'application/json'},
    body: JSON.stringify({model, max_tokens: maxTokens, system: sistema, messages: [{role: 'user', content: usuario}]}),
    signal: AbortSignal.timeout(timeoutMs),
  });
  const j = await r.json();
  if (!r.ok) throw Error(`anthropic HTTP ${r.status}: ${JSON.stringify(j).slice(0, 500)}`);
  return {texto: (j.content || []).filter(c => c.type === 'text').map(c => c.text).join(''), uso: j.usage || null};
}

async function openai(sistema, usuario) {
  const key = process.env.OPENAI_API_KEY;
  if (!key) throw Error('OPENAI_API_KEY ausente');
  if (!model) throw Error('MCORE_MODEL é obrigatório para o provedor openai');
  const base = (process.env.OPENAI_BASE_URL || 'https://api.openai.com/v1').replace(/\/$/, '');
  const r = await fetch(base + '/chat/completions', {
    method: 'POST',
    headers: {authorization: 'Bearer ' + key, 'content-type': 'application/json'},
    body: JSON.stringify({model, max_completion_tokens: maxTokens,
      messages: [{role: 'system', content: sistema}, {role: 'user', content: usuario}]}),
    signal: AbortSignal.timeout(timeoutMs),
  });
  const j = await r.json();
  if (!r.ok) throw Error(`openai HTTP ${r.status}: ${JSON.stringify(j).slice(0, 500)}`);
  return {texto: j.choices?.[0]?.message?.content || '', uso: j.usage || null};
}

function extrairJson(texto) {
  const a = texto.indexOf('{'), b = texto.lastIndexOf('}');
  if (a >= 0 && b > a) {
    try { return JSON.parse(texto.slice(a, b + 1)); } catch { /* cai abaixo */ }
  }
  return {tipo: 'sem_progresso', erro: 'resposta não-JSON', bruto: texto.slice(0, 20000)};
}

async function main() {
  const pacote = JSON.parse(readFileSync(0, 'utf8'));
  const usuario = 'Pacote do diretor (JSON):\n' + JSON.stringify(pacote);
  let saida;
  if (provider === 'mock') saida = mock(pacote);
  else if (provider === 'anthropic') saida = await anthropic(SISTEMA, usuario);
  else if (provider === 'openai') saida = await openai(SISTEMA, usuario);
  else throw Error('MCORE_PROVIDER desconhecido: ' + provider);
  const resposta = extrairJson(saida.texto);
  process.stdout.write(JSON.stringify({executor: {provider, model}, uso: saida.uso, resposta,
    estado: 'nao_verificado', certificate_issued: false}));
}

main().catch(e => { process.stderr.write(String(e && e.stack || e) + '\n'); process.exit(1); });
