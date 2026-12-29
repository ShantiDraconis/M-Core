#!/usr/bin/env node
// Verificador independente das respostas dos executores de IA: o kernel do Lean decide.
// uso: node atk-kernel/mcnf/verificar_lean.mjs DIRETORIO_DO_CICLO
// Para cada <job>.json do ciclo com código em returned.resposta.lean:
//   1. recusa o fonte se tiver sorry, admit, axiom, native_decide, implemented_by, extern ou unsafe;
//   2. grava <ciclo>/lean/<job>.lean, acrescenta `#print axioms` de cada teorema e compila
//      (padrão: `lake env lean` dentro de atk-kernel; MCORE_LEAN_CMD troca o comando, para testes);
//   3. KERNEL_OK só se compilou sem erro, sem `sorry` e todo teorema usa no máximo
//      propext, Classical.choice e Quot.sound.
// KERNEL_OK não é certificado nem muda bandeira terminal: é compilação local, sem CI (grau 50 no Veritas).
// Cada resultado sai com vetor (pró, contra) e relatório V/F/C/N que soma 100.
import {readFileSync, writeFileSync, readdirSync, mkdirSync, existsSync, renameSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {join, resolve, dirname} from 'node:path';
import {fileURLToPath} from 'node:url';

const PERMITIDOS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const PROIBIDOS = /\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*(private\s+|protected\s+)?axiom\s|@\[\s*extern/m;
const kernelDir = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const timeoutS = Number(process.env.MCORE_LEAN_TIMEOUT || 900);

function semComentarios(s) {
  let out = '', i = 0, prof = 0;
  while (i < s.length) {
    if (s.startsWith('/-', i)) { prof++; i += 2; continue; }
    if (prof && s.startsWith('-/', i)) { prof--; i += 2; continue; }
    if (prof) { out += s[i] === '\n' ? '\n' : ' '; i++; continue; }
    if (s.startsWith('--', i)) { const j = s.indexOf('\n', i); i = j < 0 ? s.length : j; continue; }
    out += s[i++];
  }
  return out;
}

function teoremas(fonte) {
  const nomes = [], pilha = [];
  for (const linha of semComentarios(fonte).split('\n')) {
    let m;
    if ((m = linha.match(/^\s*namespace\s+(\S+)/))) pilha.push(m[1]);
    else if ((m = linha.match(/^\s*end\s+(\S+)/)) && pilha.length && pilha[pilha.length - 1] === m[1]) pilha.pop();
    else if ((m = linha.match(/^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s:({\[]+)/))) {
      const n = m[1].startsWith('_root_.') ? m[1].slice(7) : [...pilha, m[1]].join('.');
      nomes.push(n);
    }
  }
  return [...new Set(nomes)];
}

// Fecho de imports `ATK.*` de um fonte (só arquivos do próprio repositório).
function fechoATK(fonte) {
  const vistos = new Set(), pilha = [...fonte.matchAll(/^import\s+(ATK[\w.]*)/gm)].map(m => m[1]);
  while (pilha.length) {
    const m = pilha.pop();
    if (vistos.has(m)) continue;
    vistos.add(m);
    try { for (const x of readFileSync(join(kernelDir, m.replace(/\./g, '/') + '.lean'), 'utf8').matchAll(/^import\s+(ATK[\w.]*)/gm)) pilha.push(x[1]); }
    catch { /* módulo inexistente: o lean acusa */ }
  }
  return [...vistos];
}

// Um job que importa módulos do ATK precisa deles compilados (sem isso: "unknown module prefix 'ATK'").
// Compila só o fecho, se for pequeno (MCORE_ATK_IMPORT_MAX módulos, padrão 12); com o Mathlib do cache.
function prepararImportsATK(arquivo) {
  if (process.env.MCORE_LEAN_CMD) return null;
  const fonte = readFileSync(arquivo, 'utf8');
  const diretos = [...fonte.matchAll(/^import\s+(ATK[\w.]*)/gm)].map(m => m[1]);
  if (!diretos.length) return null;
  const fecho = fechoATK(fonte), max = Number(process.env.MCORE_ATK_IMPORT_MAX || 12);
  if (fecho.length > max) return `fecho ATK com ${fecho.length} módulos (> ${max}); compilar pela auditoria do kernel`;
  const r = spawnSync('lake', ['build', ...diretos], {cwd: kernelDir, encoding: 'utf8', timeout: timeoutS * 1000, maxBuffer: 64 * 1024 * 1024});
  return r.status === 0 ? null : `lake build ${diretos.join(' ')} falhou: ${((r.stdout || '') + (r.stderr || '')).split('\n').filter(l => /error/.test(l)).slice(0, 3).join(' | ')}`;
}

function compilar(arquivo) {
  const falhaImports = prepararImportsATK(arquivo);
  if (falhaImports) return {status: 1, sinal: null, erro: null, log: 'error: ' + falhaImports};
  const cmd = process.env.MCORE_LEAN_CMD;
  const [exe, ...args] = cmd ? [cmd, arquivo] : ['lake', 'env', 'lean', arquivo];
  const r = spawnSync(exe, args, {cwd: kernelDir, encoding: 'utf8', timeout: timeoutS * 1000, maxBuffer: 64 * 1024 * 1024});
  return {status: r.status, sinal: r.signal, erro: r.error ? String(r.error) : null, log: (r.stdout || '') + (r.stderr || '')};
}

// Cache do kernel: a mesma fonte com o mesmo Lean e o mesmo Mathlib não é compilada duas vezes (lotes, censo e IA).
// Chave = sha256(fonte + lean-toolchain + lake-manifest). Só resultados determinísticos entram (não timeout nem sinal).
const cachePath = process.env.MCORE_KERNEL_CACHE || (process.env.MCORE_STATE_DIR ? join(process.env.MCORE_STATE_DIR, 'kernel_cache.json') : '');
const ambiente = (() => { try { return readFileSync(join(kernelDir, 'lean-toolchain'), 'utf8') + readFileSync(join(kernelDir, 'lake-manifest.json'), 'utf8'); } catch { return ''; } })()
  + (process.env.MCORE_LEAN_CMD || 'lake env lean');
let cache = {};
try { if (cachePath && existsSync(cachePath)) cache = JSON.parse(readFileSync(cachePath, 'utf8')); } catch { cache = {}; }
const chave = fonte => createHash('sha256').update(fonte).update('\0').update(ambiente).digest('hex');
function gravarCache() {
  if (!cachePath) return;
  try { writeFileSync(cachePath + '.tmp', JSON.stringify(cache)); renameSync(cachePath + '.tmp', cachePath); } catch { /* cache é otimização */ }
}
let acertos = 0;
function verificarComCache(job, fonte, dirLean) {
  const k = chave(fonte);
  // Falha antiga por falta do ATK no caminho não é do fonte: verifica de novo (agora o fecho é compilado).
  const velhaSemATK = cache[k] && cache[k].estado === 'KERNEL_FALHOU' && /unknown module prefix 'ATK'/.test(cache[k].motivo || '');
  if (cache[k] && !velhaSemATK) { acertos++; return {...cache[k], cache: true}; }
  const r = verificar(job, fonte, dirLean);
  const deterministico = r.estado !== 'KERNEL_FALHOU' || !/sinal |ETIMEDOUT|spawnSync|exit null/.test(r.motivo || '');
  if (deterministico) {
    const {log, arquivo, ...guardar} = r;
    cache[k] = {...guardar, verificado_em: new Date().toISOString()};
    gravarCache();
  }
  return r;
}

function verificar(job, fonte, dirLean) {
  const nomes = teoremas(fonte);
  if (PROIBIDOS.test(semComentarios(fonte))) return {estado: 'RECUSADO_FONTE', motivo: 'sorry/admit/axiom/native_decide/implemented_by/extern/unsafe no código', teoremas: nomes};
  if (!nomes.length) return {estado: 'RECUSADO_FONTE', motivo: 'nenhum theorem/lemma', teoremas: nomes};
  const arquivo = join(dirLean, job.replace(/[^A-Za-z0-9_.-]/g, '_') + '.lean');
  writeFileSync(arquivo, fonte + '\n\n-- acrescentado pelo verificador\n' + nomes.map(n => `#print axioms ${n}`).join('\n') + '\n');
  const c = compilar(arquivo);
  const log = c.log;
  const erros = log.split('\n').filter(l => /(^|:\s*)error\b/.test(l));
  const axiomas = {};
  for (const m of log.matchAll(/'(\S+?)' depends on axioms: \[([^\]]*)\]/g))
    axiomas[m[1]] = m[2].split(',').map(a => a.trim()).filter(Boolean);
  for (const m of log.matchAll(/'(\S+?)' does not depend on any axioms/g)) axiomas[m[1]] = [];
  const faltando = nomes.filter(n => !(n in axiomas));
  const ruins = Object.entries(axiomas).filter(([, ax]) => ax.some(a => !PERMITIDOS.has(a)));
  const ok = c.status === 0 && !c.erro && !erros.length && !/declaration uses 'sorry'/.test(log) && !faltando.length && !ruins.length;
  return {estado: ok ? 'KERNEL_OK' : 'KERNEL_FALHOU', arquivo, teoremas: nomes, axiomas,
    motivo: ok ? '' : [c.erro, c.sinal && 'sinal ' + c.sinal, c.status !== 0 && 'exit ' + c.status, erros.length && erros.slice(0, 5).join(' | '),
      faltando.length && 'sem #print axioms: ' + faltando.join(', '), ruins.length && 'axiomas fora do padrão: ' + JSON.stringify(ruins)].filter(Boolean).join('; '),
    log: log.slice(-8000)};
}

const dir = resolve(process.argv[2] || '');
if (!process.argv[2]) { console.error('uso: verificar_lean.mjs DIRETORIO_DO_CICLO'); process.exit(2); }
const dirLean = join(dir, 'lean');
mkdirSync(dirLean, {recursive: true});
const resultados = [];
// Anexo = JSON de dados guardado junto do lote (checagem numérica, verificação antiga): não tem `state`
// nem `returned`, logo não é job. Fica listado em `anexos` e não conta como SEM_RESPOSTA.
const anexos = [];
for (const f of readdirSync(dir).filter(f => f.endsWith('.json') && f !== 'verificacao.json').sort()) {
  let r; try { r = JSON.parse(readFileSync(join(dir, f), 'utf8')); } catch { continue; }
  if (!r || typeof r !== 'object' || Array.isArray(r) || !('state' in r || 'returned' in r)) { anexos.push(f); continue; }
  const job = r.id || f.replace(/\.json$/, '');
  const resp = r.returned?.resposta;
  if (r.state !== 'worker_returned_unverified' || !resp) {
    const motivo = r.error || r.stderr?.slice(0, 300)
      || (r.state !== 'worker_returned_unverified' ? `state=${r.state ?? 'ausente'}` : 'sem returned.resposta');
    resultados.push({job, estado: 'SEM_RESPOSTA', motivo}); continue;
  }
  if (!resp.lean || !String(resp.lean).trim()) { resultados.push({job, estado: 'SEM_LEAN', tipo: resp.tipo || null}); continue; }
  resultados.push({job, tipo: resp.tipo || null, ...verificarComCache(job, String(resp.lean), dirLean)});
}
// Vetor Veritas (pró, contra) em %, CALCULADO pelo verificador, nunca declarado pela IA.
// Graus como em veritas/regras.json: kernel local sem CI = 50; resposta sem código checado = 0.
// Uma refutação ou contraexemplo que passa no kernel conta do lado contra.
function vetor(r) {
  if (r.estado !== 'KERNEL_OK') return {pro: 0, contra: 0};
  return (r.tipo === 'refutacao' || r.tipo === 'contraexemplo') ? {pro: 0, contra: 50} : {pro: 50, contra: 0};
}
function relatorio({pro, contra}) {
  const c = Math.min(pro, contra);
  return {verdadeiro: pro - c, falso: contra - c, coexistente: c, nada: 100 - Math.max(pro, contra)};
}
for (const r of resultados) { r.vetor = vetor(r); r.relatorio = relatorio(r.vetor); }
const resumo = {};
for (const r of resultados) resumo[r.estado] = (resumo[r.estado] || 0) + 1;
const media = k => resultados.length ? Math.round(resultados.reduce((a, r) => a + r.relatorio[k], 0) / resultados.length) : 0;
resumo.relatorio_medio = {verdadeiro: media('verdadeiro'), falso: media('falso'), coexistente: media('coexistente'), nada: media('nada')};
resumo.do_cache = acertos;
const saida = {resumo, resultados, anexos, kernel: process.env.MCORE_LEAN_CMD || 'lake env lean', certificate_issued: false};
writeFileSync(join(dir, 'verificacao.json.tmp'), JSON.stringify(saida, null, 2));
renameSync(join(dir, 'verificacao.json.tmp'), join(dir, 'verificacao.json'));
console.log(JSON.stringify({resumo, ...(anexos.length ? {anexos} : {}), certificate_issued: false}));
