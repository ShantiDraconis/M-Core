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
const pendentes = indice.filter(e => !cat.arquivos[e.blob]).slice(0, porCiclo);
const tmp = join(estadoDir, 'lote-censo');
rmSync(tmp, {recursive: true, force: true}); mkdirSync(tmp, {recursive: true});
for (const e of pendentes) {
  const lean = readFileSync(join(extraido, 'lean', e.blob + '.lean'), 'utf8');
  writeFileSync(join(tmp, e.blob + '.json'), JSON.stringify({id: e.blob, state: 'worker_returned_unverified',
    returned: {resposta: {tipo: 'prova', lean}}}));
}
if (pendentes.length) {
  const v = spawnSync(process.execPath, [join(dirname(fileURLToPath(import.meta.url)), 'verificar_lean.mjs'), tmp],
    {encoding: 'utf8', maxBuffer: 256 * 1024 * 1024});
  if (v.status !== 0) { console.error('SHANTI_CENSO_VERIFICADOR_FALHOU ' + (v.stderr || '').slice(0, 500)); process.exit(1); }
  const ver = JSON.parse(readFileSync(join(tmp, 'verificacao.json'), 'utf8'));
  const porBlob = Object.fromEntries(ver.resultados.map(r => [r.job, r]));
  const agora = new Date().toISOString();
  for (const e of pendentes) {
    const r = porBlob[e.blob] || {estado: 'SEM_RESPOSTA'};
    const estado = r.estado === 'RECUSADO_FONTE' && r.motivo === 'nenhum theorem/lemma' ? 'SEM_TEOREMA' : r.estado;
    cat.arquivos[e.blob] = {repo: e.repo, caminho: e.caminho, estado, teoremas: r.teoremas || [], axiomas: r.axiomas || {},
      relatorio: r.relatorio || {verdadeiro: 0, falso: 0, coexistente: 0, nada: 100},
      motivo: (r.motivo || '').slice(0, 400), testado_em: agora};
  }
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
console.log('SHANTI_CENSO_SUMMARY ' + JSON.stringify({...cat.resumo, neste_ciclo: pendentes.length}));
