#!/usr/bin/env node
// Censo do núcleo: compila no kernel, aos poucos, TODO arquivo .lean distinto de todos os repositórios, branches e
// histórico (extraídos por censo_extrair.py) e acumula um catálogo com o estado e o vetor V/F/C/N de cada um.
// uso: node atk-kernel/mcnf/censo.mjs DIR_EXTRAIDO DIR_ESTADO   (MCORE_CENSO_POR_CICLO arquivos por chamada)
// Estados: KERNEL_OK (compila, só axiomas padrão) · RECUSADO_FONTE (tem sorry/axiom: hipótese, ainda nada) ·
// KERNEL_FALHOU (erro, inclusive dependência que não existe na main) · SEM_TEOREMA. Nada vira certificado.
import {readFileSync, writeFileSync, mkdirSync, existsSync, rmSync, renameSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {join, dirname, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';

const [extraido, estadoDir] = process.argv.slice(2).map(p => p && resolve(p));
if (!extraido || !estadoDir) { console.error('uso: censo.mjs DIR_EXTRAIDO DIR_ESTADO'); process.exit(2); }
const porCiclo = Math.max(1, Number(process.env.MCORE_CENSO_POR_CICLO) || 100);
mkdirSync(estadoDir, {recursive: true});
const indice = JSON.parse(readFileSync(join(extraido, 'indice.json'), 'utf8'));
const catPath = join(estadoDir, 'catalogo.json');
const cat = existsSync(catPath) ? JSON.parse(readFileSync(catPath, 'utf8')) : {arquivos: {}};
// Só compila sozinho o que importa apenas bibliotecas presentes no kernel (Mathlib, Std, Lean, Init, Batteries...).
// Arquivo que importa módulo do próprio projeto (ATK.*, MCore.*, ...) não compila fora do seu projeto e ramo:
// fica registrado como DEPENDE_DO_PROJETO, com a lista de imports, sem gastar CPU (o build do projeto o verifica).
// Com a ATK compilada por completo no volume (MCORE_CENSO_ATK_PRONTO=1), ATK.* também conta como biblioteca presente.
const BASE = process.env.MCORE_CENSO_ATK_PRONTO === '1'
  ? /^(Mathlib|Std|Lean|Init|Batteries|Aesop|Qq|Plausible|ProofWidgets|ImportGraph|LeanSearchClient|ATK)(\.|$)/
  : /^(Mathlib|Std|Lean|Init|Batteries|Aesop|Qq|Plausible|ProofWidgets|ImportGraph|LeanSearchClient)(\.|$)/;
const orcamentoMs = Math.max(1, Number(process.env.MCORE_CENSO_MAX_MIN) || 20) * 60000;
const pedaco = Math.max(1, Number(process.env.MCORE_CENSO_PEDACO) || 10);
const inicio = Date.now();
const salvar = () => { writeFileSync(catPath + '.tmp', JSON.stringify(cat)); renameSync(catPath + '.tmp', catPath); };
// Reclassifica (sem recompilar) o que ciclos antigos marcaram KERNEL_FALHOU só por faltar o build do projeto.
let reclass = 0;
for (const e of indice) {
  const a = cat.arquivos[e.blob];
  if (!a || a.estado !== 'KERNEL_FALHOU') continue;
  let lean; try { lean = readFileSync(join(extraido, 'lean', e.blob + '.lean'), 'utf8'); } catch { continue; }
  const doProj = [...lean.matchAll(/^import\s+(\S+)/gm)].map(m => m[1]).filter(m => !/^(Mathlib|Std|Lean|Init|Batteries|Aesop|Qq|Plausible|ProofWidgets|ImportGraph|LeanSearchClient)(\.|$)/.test(m));
  if (doProj.length) { cat.arquivos[e.blob] = {...a, estado: 'DEPENDE_DO_PROJETO', imports_do_projeto: doProj.slice(0, 20), motivo_anterior: a.motivo}; reclass++; }
}
// Pontas dos ramos antes do histórico; foco por caminho, não como atestado matemático.
const foco = /hodge|bsd|birch|yang.?mills|riemann|navier|beal|pvsnp|terminal|closedmath|finalroot/i;
const fila = indice.filter(e => !cat.arquivos[e.blob]).sort((a,b) =>
  Number(Boolean(b.atual))-Number(Boolean(a.atual)) ||
  Number(foco.test(b.caminho))-Number(foco.test(a.caminho)) ||
  a.caminho.localeCompare(b.caminho));
// Relevância: termos das 14 lacunas do FINAL_ROOT real (ATK.ClosedMathReal.Lacunas) e das obrigações O/B/L.
const TERMOS = /ZeroFora|RiemannHypothesis|riemannZeta|ExclusaoResidual|Beal|FermatLastTheorem|Enstroph|Enstrofia|NavierStokes|ponteB3|SATNotInP|PvsNP|SAT\b|Modularidade|MordellWeil|EllipticCurve|GrossZagier|Kolyvagin|BSD|RankOpen|Hodge|Lefschetz|YangMills|ConstructiveYM|OsterwalderSchrader|Lacunas|produtor|ponteB\d|FINAL_ROOT|ClosedMath/g;
const candidatos = [];
let semCpu = 0;
for (const e of fila) {
  const lean = readFileSync(join(extraido, 'lean', e.blob + '.lean'), 'utf8');
  const imports = [...lean.matchAll(/^import\s+(\S+)/gm)].map(m => m[1]);
  const doProjeto = imports.filter(m => !BASE.test(m));
  if (doProjeto.length) {
    cat.arquivos[e.blob] = {repo: e.repo, caminho: e.caminho, estado: 'DEPENDE_DO_PROJETO', imports_do_projeto: doProjeto.slice(0, 20),
      teoremas: [], axiomas: {}, relatorio: {verdadeiro: 0, falso: 0, coexistente: 0, nada: 100}, motivo: '', testado_em: new Date().toISOString()};
    semCpu++;
  } else candidatos.push({e, lean, relevancia: (lean.match(TERMOS) || []).length});
}
// Ordem: versão atual de algum ramo primeiro, depois mais termos das lacunas, depois a ordem da extração.
const compilaveis = candidatos.map((c, i) => ({...c, i}))
  .sort((a, b) => (Number(!!b.e.atual) - Number(!!a.e.atual)) || (b.relevancia - a.relevancia) || (a.i - b.i)).slice(0, porCiclo);
if (semCpu || reclass) salvar();
const pendentes = [];
const tmp = join(estadoDir, 'lote-censo');
for (let i = 0; i < compilaveis.length && Date.now() - inicio < orcamentoMs; i += pedaco) {
  const parte = compilaveis.slice(i, i + pedaco);
  rmSync(tmp, {recursive: true, force: true}); mkdirSync(tmp, {recursive: true});
  for (const {e, lean} of parte)
    writeFileSync(join(tmp, e.blob + '.json'), JSON.stringify({id: e.blob, state: 'worker_returned_unverified', returned: {resposta: {tipo: 'prova', lean}}}));
  const v = spawnSync(process.execPath, [join(dirname(fileURLToPath(import.meta.url)), 'verificar_lean.mjs'), tmp],
    {encoding: 'utf8', maxBuffer: 256 * 1024 * 1024});
  if (v.status !== 0) { console.error('SHANTI_CENSO_VERIFICADOR_FALHOU ' + (v.stderr || '').slice(0, 500)); break; }
  const ver = JSON.parse(readFileSync(join(tmp, 'verificacao.json'), 'utf8'));
  const porBlob = Object.fromEntries(ver.resultados.map(r => [r.job, r]));
  const agora = new Date().toISOString();
  for (const {e} of parte) {
    const r = porBlob[e.blob] || {estado: 'SEM_RESPOSTA'};
    const estado = r.estado === 'RECUSADO_FONTE' && r.motivo === 'nenhum theorem/lemma' ? 'SEM_TEOREMA' : r.estado;
    cat.arquivos[e.blob] = {repo: e.repo, caminho: e.caminho, estado, teoremas: r.teoremas || [], axiomas: r.axiomas || {},
      relatorio: r.relatorio || {verdadeiro: 0, falso: 0, coexistente: 0, nada: 100},
      motivo: (r.motivo || '').slice(0, 400), testado_em: agora, relevancia: compilaveis.find(c => c.e.blob === e.blob)?.relevancia ?? 0, ...(r.cache ? {do_cache: true} : {})};
    pendentes.push(e);
  }
  salvar();  // a cada pedaço: um ciclo interrompido não perde o que já compilou
}
const todos = Object.values(cat.arquivos);
const porEstado = {};
for (const a of todos) porEstado[a.estado] = (porEstado[a.estado] || 0) + 1;
const media = k => todos.length ? Math.round(todos.reduce((s, a) => s + a.relatorio[k], 0) / todos.length) : 0;
cat.resumo = {arquivos_distintos: indice.length, testados: todos.length, faltam: indice.length - todos.length, por_estado: porEstado,
  teoremas_no_kernel: todos.filter(a => a.estado === 'KERNEL_OK').reduce((s, a) => s + a.teoremas.length, 0),
  relatorio_medio: {verdadeiro: media('verdadeiro'), falso: media('falso'), coexistente: media('coexistente'), nada: media('nada')},
  atualizado_em: new Date().toISOString(), certificate_issued: false};
writeFileSync(catPath + '.tmp', JSON.stringify(cat)); renameSync(catPath + '.tmp', catPath);
console.log('SHANTI_CENSO_SUMMARY ' + JSON.stringify({...cat.resumo, compilados_neste_ciclo: pendentes.length,
  registrados_sem_cpu: semCpu, reclassificados: reclass, minutos: Math.round((Date.now() - inicio) / 60000)}));
