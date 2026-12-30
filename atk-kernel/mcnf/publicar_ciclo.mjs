#!/usr/bin/env node
// Publica no GitHub o relatório e os arquivos do último ciclo dos agentes (serviço shanti-agentes-ia).
// Uso: node atk-kernel/mcnf/publicar_ciclo.mjs [STATE_DIR]
// Variáveis:
//   MCORE_GITHUB_TOKEN_REGISTRO  token do GitHub com escrita só no repositório (Contents: Read and write).
//                                Sem ele, o relatório sai só no log (SHANTI_AGENTES_RELATORIO).
//   MCORE_REGISTRO_REPO          padrão ShantiDraconis/M-Core
//   MCORE_REGISTRO_BRANCH        padrão railway/agentes-ciclos (branch própria, fora do main e sem redeploy)
// Tudo que sai daqui passa por máscara de segredos e por uma varredura que recusa a publicação se sobrar algo.
// Nada aqui é certificado: KERNEL_OK é só compilação local.
import {readFileSync,writeFileSync,existsSync,readdirSync,mkdirSync,mkdtempSync,rmSync,statSync} from 'node:fs';
import {join} from 'node:path';
import {tmpdir} from 'node:os';
import {spawnSync} from 'node:child_process';
import {lerTrava, gastoTotal, orcamento} from './travas_custo.mjs';

const dir = process.argv[2] || process.env.MCORE_STATE_DIR || '/data/agentes';
const lerJson = p => { try { return JSON.parse(readFileSync(p, 'utf8')); } catch { return null; } };
const runtime = lerJson(join(dir, 'runtime.json'));
if (!runtime || !Number.isInteger(runtime.cycle) || runtime.cycle < 1) { console.log('SHANTI_PUBLICACAO_SEM_CICLO'); process.exit(0); }
const ciclo = runtime.cycle;
if (!/^WORKER_RESULTS_/.test(String(runtime.status))) { console.log('SHANTI_PUBLICACAO_SEM_CICLO_NOVO ' + JSON.stringify({ciclo, status: runtime.status})); process.exit(0); }
const pasta = join(dir, 'cycle-' + ciclo);
if (!existsSync(pasta)) { console.log('SHANTI_PUBLICACAO_SEM_PASTA ' + JSON.stringify({ciclo})); process.exit(0); }
// Cada ciclo sobe uma vez: com os agentes pausados o runtime fica no mesmo ciclo, e as execuções seguintes não
// repetem o commit (o estado de cada execução vai em registro/agentes/STATUS.json, pelo saude.mjs).
const publicado = lerJson(join(dir, 'PUBLICADO.json'));
if (publicado && publicado.ciclo === ciclo) { console.log('SHANTI_PUBLICACAO_JA_FEITA ' + JSON.stringify({ciclo, em: publicado.em})); process.exit(0); }

// Máscara: chaves de API e tokens conhecidos, cabeçalhos de autenticação, valores de variáveis com nome de segredo.
const SEGREDOS = [
  [/sk-ant-[A-Za-z0-9_-]{8,}/g, 'sk-ant-***'],
  [/sk-(proj-)?[A-Za-z0-9_-]{20,}/g, 'sk-***'],
  [/gh[pousr]_[A-Za-z0-9]{20,}/g, 'gh*_***'],
  [/github_pat_[A-Za-z0-9_]{20,}/g, 'github_pat_***'],
  [/xox[baprs]-[A-Za-z0-9-]{10,}/g, 'xox*-***'],
  [/AKIA[0-9A-Z]{16}/g, 'AKIA***'],
  [/-----BEGIN [A-Z ]*PRIVATE KEY-----[\s\S]*?-----END [A-Z ]*PRIVATE KEY-----/g, '[chave privada removida]'],
  [/((?:x-api-key|authorization|proxy-authorization)["']?\s*[:=]\s*["']?)(?:Bearer\s+)?[^\s"',}]+/gi, '$1***'],
  [/(Bearer\s+)[A-Za-z0-9._~+/=-]{12,}/g, '$1***'],
  [/(\b[A-Z0-9_]*(?:API_KEY|TOKEN|SECRET|PASSWORD|OAUTH)[A-Z0-9_]*\s*[=:]\s*["']?)[^\s"',}]+/g, '$1***'],
];
const mascarar = t => SEGREDOS.reduce((s, [re, sub]) => s.replace(re, sub), String(t));
const RESTO = /(sk-ant-[A-Za-z0-9_-]{8,}|gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|-----BEGIN [A-Z ]*PRIVATE KEY-----)/;
// Os próprios valores das variáveis de segredo do processo nunca podem aparecer.
const valoresSecretos = Object.entries(process.env)
  .filter(([k, v]) => /API_KEY|TOKEN|SECRET|PASSWORD|OAUTH/.test(k) && v && v.length >= 12).map(([, v]) => v);
const limpo = t => !RESTO.test(t) && !valoresSecretos.some(v => t.includes(v));

// Relatório: um registro por pacote, com motivo da falha, provedor, modelo, tokens e estado no kernel.
const verificacao = lerJson(join(pasta, 'verificacao.json'));
const porJob = Object.fromEntries(((verificacao && verificacao.resultados) || []).map(r => [r.job, r]));
const arquivosJob = readdirSync(pasta).filter(f => f.endsWith('.json') && f !== 'verificacao.json');
const pacotes = [];
const tokens = {entrada: 0, saida: 0, cache_leitura: 0, cache_escrita: 0};
for (const f of arquivosJob) {
  const r = lerJson(join(pasta, f)); if (!r || !r.id) continue;
  const ret = r.returned || null, uso = (ret && ret.uso) || null;
  const u = (uso && (uso.usage || uso)) || {};
  const e = Number(u.input_tokens ?? u.prompt_tokens ?? 0), s = Number(u.output_tokens ?? u.completion_tokens ?? 0);
  tokens.entrada += e; tokens.saida += s;
  tokens.cache_leitura += Number(u.cache_read_input_tokens ?? 0); tokens.cache_escrita += Number(u.cache_creation_input_tokens ?? 0);
  const v = porJob[r.id] || {};
  pacotes.push({job: r.id, estado_worker: r.state, exit: r.exit ?? null, sinal: r.signal || null, erro: r.error || null,
    stderr: r.state === 'worker_failed' ? mascarar(String(r.stderr || '').trim()).slice(0, 2000) : undefined,
    provedor: ret?.executor?.provider || null, modelo: ret?.executor?.model || null,
    tokens: {entrada: e, saida: s}, custo_usd_estimado: ret?.custo_usd ?? null, custo_usd_informado: uso?.total_cost_usd ?? null,
    request_id: ret?.parada?.request_id || null,
    tipo_resposta: ret?.resposta?.tipo || null, parada: ret?.parada || null,
    inicio_resposta: ret?.resposta?.bruto != null ? mascarar(String(ret.resposta.bruto)).slice(0, 300) : null, kernel: v.estado || null, motivo_kernel: v.motivo ? mascarar(v.motivo).slice(0, 1000) : null,
    packet_hash: r.packet_hash || null});
}
const relatorio = {ciclo, status: runtime.status, gerado_em: new Date().toISOString(),
  servico: 'shanti-agentes-ia', deployment_railway: process.env.RAILWAY_DEPLOYMENT_ID || null,
  commit_fonte: process.env.RAILWAY_GIT_COMMIT_SHA || null,
  provedores: process.env.MCORE_PROVIDERS || null, modelo: process.env.ANTHROPIC_MODEL || process.env.MCORE_MODEL || null,
  ciclo_final: process.env.MCORE_CICLO_FINAL || null, jobs: runtime.jobs ?? pacotes.length, offset: runtime.offset ?? null,
  fila: runtime.queued ?? null,
  estados: pacotes.reduce((a, p) => (a[p.estado_worker] = (a[p.estado_worker] || 0) + 1, a), {}),
  kernel: pacotes.reduce((a, p) => (p.kernel && (a[p.kernel] = (a[p.kernel] || 0) + 1), a), {}),
  tokens, custo_ciclo_usd: +pacotes.reduce((a, p) => a + (Number(p.custo_usd_estimado) || 0), 0).toFixed(4),
  gasto_acumulado_usd: +gastoTotal().toFixed(4), orcamento_usd: orcamento(), trava: lerTrava(),
  verificacao_resumo: verificacao?.resumo || null, pacotes, certificate_issued: false};
const resumoLog = {ciclo, estados: relatorio.estados, kernel: relatorio.kernel, tokens, custo_ciclo_usd: relatorio.custo_ciclo_usd, gasto_acumulado_usd: relatorio.gasto_acumulado_usd, orcamento_usd: relatorio.orcamento_usd, trava: relatorio.trava ? {id: relatorio.trava.id, motivo: relatorio.trava.motivo, categoria: relatorio.trava.categoria ?? null} : null,
  respostas: pacotes.filter(p => p.estado_worker !== 'worker_failed').map(p => ({job: p.job, tipo: p.tipo_resposta, parada: p.parada, saida: p.tokens.saida, custo_usd: p.custo_usd_estimado, inicio: (p.inicio_resposta || '').slice(0, 160)})),
  falhas: pacotes.filter(p => p.estado_worker === 'worker_failed').map(p => ({job: p.job, exit: p.exit, erro: p.erro, stderr: (p.stderr || '').split('\n').slice(0, 2).join(' | ').slice(0, 400)}))};
const linhaLog = mascarar(JSON.stringify(resumoLog));
console.log('SHANTI_AGENTES_RELATORIO ' + (limpo(linhaLog) ? linhaLog : JSON.stringify({ciclo, aviso: 'resumo retido pela varredura de segredos'})));

const token = process.env.MCORE_GITHUB_TOKEN_REGISTRO;
if (!token) { console.log('SHANTI_PUBLICACAO_SEM_TOKEN ' + JSON.stringify({ciclo})); process.exit(0); }
const repo = process.env.MCORE_REGISTRO_REPO || 'ShantiDraconis/M-Core';
const branch = process.env.MCORE_REGISTRO_BRANCH || 'railway/agentes-ciclos';

// Monta os arquivos mascarados em memória e recusa tudo se a varredura achar resto de segredo.
const saida = {};
const alvo = `registro/agentes/ciclo-${String(ciclo).padStart(3, '0')}`;
saida[`${alvo}/RELATORIO.json`] = JSON.stringify(relatorio, null, 2) + '\n';
saida[`${alvo}/runtime.json`] = mascarar(readFileSync(join(dir, 'runtime.json'), 'utf8'));
const LIMITE = 2 * 1024 * 1024;
for (const f of readdirSync(pasta)) {
  const p = join(pasta, f);
  if (statSync(p).isFile() && statSync(p).size <= LIMITE && /\.(json|lean|txt|md)$/.test(f)) saida[`${alvo}/${f}`] = mascarar(readFileSync(p, 'utf8'));
}
if (existsSync(join(pasta, 'lean'))) for (const f of readdirSync(join(pasta, 'lean')).filter(f => f.endsWith('.lean'))) {
  const p = join(pasta, 'lean', f); if (statSync(p).size <= LIMITE) saida[`${alvo}/lean/${f}`] = mascarar(readFileSync(p, 'utf8'));
}
const sujos = Object.entries(saida).filter(([, t]) => !limpo(t)).map(([k]) => k);
if (sujos.length) { console.log('SHANTI_PUBLICACAO_RETIDA ' + JSON.stringify({ciclo, arquivos: sujos})); process.exit(0); }

// Commit na branch de registro, com o token só no ambiente do git (nunca na URL gravada nem no log).
const tmp = mkdtempSync(join(tmpdir(), 'registro-'));
const b64 = Buffer.from('x-access-token:' + token).toString('base64');
const gitEnv = {...process.env, GIT_TERMINAL_PROMPT: '0', GIT_CONFIG_COUNT: '1',
  GIT_CONFIG_KEY_0: 'http.https://github.com/.extraheader', GIT_CONFIG_VALUE_0: 'AUTHORIZATION: basic ' + b64};
const git = (args, cwd = tmp) => spawnSync('git', args, {cwd, env: gitEnv, encoding: 'utf8'});
try {
  const url = process.env.MCORE_REGISTRO_URL || `https://github.com/${repo}.git`;
  let r = git(['clone', '--depth', '1', '--filter=blob:none', '--no-checkout', '--branch', branch, url, 'r']);
  const nova = r.status !== 0;
  if (nova) r = git(['clone', '--depth', '1', '--filter=blob:none', '--no-checkout', url, 'r']);
  if (r.status !== 0) throw Error('clone falhou: ' + mascarar(r.stderr).slice(0, 300));
  const w = join(tmp, 'r');
  git(['sparse-checkout', 'set', '--no-cone', `/${alvo}/`, '/registro/agentes/INDICE.json'], w);
  git(['checkout', '-q', nova ? 'HEAD' : branch], w);
  if (nova) git(['checkout', '-q', '-b', branch], w);
  for (const [k, t] of Object.entries(saida)) { mkdirSync(join(w, k, '..'), {recursive: true}); writeFileSync(join(w, k), t); }
  const indiceP = join(w, 'registro/agentes/INDICE.json');
  const indice = lerJson(indiceP) || {ciclos: {}};
  indice.ciclos[String(ciclo)] = {pasta: alvo, status: relatorio.status, estados: relatorio.estados, kernel: relatorio.kernel, tokens, gerado_em: relatorio.gerado_em};
  writeFileSync(indiceP, JSON.stringify(indice, null, 2) + '\n');
  git(['add', '-A', 'registro/agentes'], w);
  const msg = `Registro: ciclo ${ciclo} dos agentes no Railway (${Object.entries(relatorio.estados).map(([k, v]) => `${k} ${v}`).join(', ') || 'sem pacotes'}) [skip ci]`;
  r = git(['-c', 'user.name=shanti-agentes-ia', '-c', 'user.email=agentes@users.noreply.github.com', 'commit', '-q', '-m', msg], w);
  if (r.status !== 0) throw Error('commit falhou: ' + mascarar(r.stderr || r.stdout).slice(0, 300));
  r = git(['push', '-q', 'origin', `HEAD:refs/heads/${branch}`], w);
  if (r.status !== 0) throw Error('push falhou: ' + mascarar(r.stderr).slice(0, 300));
  writeFileSync(join(dir, 'PUBLICADO.json'), JSON.stringify({ciclo, branch, em: new Date().toISOString()}) + '\n');
  console.log('SHANTI_PUBLICACAO_OK ' + JSON.stringify({ciclo, repo, branch, pasta: alvo, arquivos: Object.keys(saida).length}));
} catch (e) {
  console.log('SHANTI_PUBLICACAO_FALHOU ' + JSON.stringify({ciclo, erro: mascarar(String(e.message || e)).slice(0, 400)}));
} finally { rmSync(tmp, {recursive: true, force: true}); }
