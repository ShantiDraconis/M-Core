#!/usr/bin/env node
// Sinal de saúde de cada execução do shanti-agentes-ia: diz em uma linha o que rodou e o que ficou parado.
//   - grava $MCORE_STATE_DIR/SAUDE.json e imprime SHANTI_SAUDE {...} no log;
//   - com MCORE_GITHUB_TOKEN_REGISTRO, publica registro/agentes/STATUS.json na branch railway/agentes-ciclos [skip ci].
// Sem tokens de IA: só lê o estado do volume e as variáveis SAUDE_* que o run_agentes.sh passa.
import {readFileSync, writeFileSync, existsSync, readdirSync, statSync, mkdtempSync, mkdirSync, rmSync} from 'node:fs';
import {join} from 'node:path';
import {tmpdir} from 'node:os';
import {spawnSync} from 'node:child_process';
import {lerTrava, gastoTotal, orcamento} from './travas_custo.mjs';

const dir = process.argv[2] || process.env.MCORE_STATE_DIR || '/data/agentes';
const lerJson = p => { try { return JSON.parse(readFileSync(p, 'utf8')); } catch { return null; } };
const r4 = x => Math.round(x * 1e4) / 1e4;

function maisRecente(pasta) {
  if (!existsSync(pasta)) return null;
  let t = 0, n = 0;
  const andar = (p, nivel) => { for (const f of readdirSync(p)) { const q = join(p, f); const s = statSync(q);
    if (s.isDirectory()) { if (nivel < 3) andar(q, nivel + 1); } else { n++; if (s.mtimeMs > t) t = s.mtimeMs; } } };
  try { andar(pasta, 0); } catch { /* pasta mudou durante a leitura */ }
  return {arquivos: n, atualizado_em: t ? new Date(t).toISOString() : null};
}

const runtime = lerJson(join(dir, 'runtime.json')) || {};
const trava = lerTrava();
const env = process.env;
const saude = {
  gerado_em: new Date().toISOString(),
  diretor: env.SAUDE_DIRETOR || 'desconhecido',          // ok | falhou | desligado
  censo: env.SAUDE_CENSO || 'desconhecido',              // ok | falhou | desligado
  kernel: env.SAUDE_KERNEL || 'desconhecido',            // pronto | indisponivel
  agentes: env.SAUDE_AGENTES || 'desconhecido',          // executado | pausado | falhou
  pausa: env.SAUDE_PAUSA || null,                        // motivo da pausa dos agentes (trava ou teto)
  ciclo: Number.isInteger(runtime.cycle) ? runtime.cycle : null,
  status_ciclo: runtime.status || null,
  teto: /^\d+$/.test(env.MCORE_CICLO_FINAL || '') ? Number(env.MCORE_CICLO_FINAL) : null,
  trava: trava ? {id: trava.id, motivo: trava.motivo, categoria: trava.detalhes?.categoria || null, em: trava.em || null} : null,
  gasto_acumulado_usd: r4(gastoTotal()),
  orcamento_usd: orcamento(),
  saida_diretor: maisRecente(join(dir, 'diretor')),
  saida_censo: maisRecente(join(dir, 'censo')),
};
const linha = JSON.stringify(saude);
if (/sk-ant-|ghp_|github_pat_/.test(linha)) { console.log('SHANTI_SAUDE_RETIDA'); process.exit(0); }
writeFileSync(join(dir, 'SAUDE.json'), JSON.stringify(saude, null, 2) + '\n');
console.log('SHANTI_SAUDE ' + linha);

const token = env.MCORE_GITHUB_TOKEN_REGISTRO;
if (!token) process.exit(0);
const repo = env.MCORE_REGISTRO_REPO || 'ShantiDraconis/M-Core';
const branch = env.MCORE_REGISTRO_BRANCH || 'railway/agentes-ciclos';
const tmp = mkdtempSync(join(tmpdir(), 'saude-'));
const b64 = Buffer.from('x-access-token:' + token).toString('base64');
const gitEnv = {...env, GIT_TERMINAL_PROMPT: '0', GIT_CONFIG_COUNT: '1',
  GIT_CONFIG_KEY_0: 'http.https://github.com/.extraheader', GIT_CONFIG_VALUE_0: 'AUTHORIZATION: basic ' + b64};
const git = (args, cwd = tmp) => spawnSync('git', args, {cwd, env: gitEnv, encoding: 'utf8'});
const semSegredo = s => String(s || '').replace(/[A-Za-z0-9_\-]{30,}/g, '***').slice(0, 300);
try {
  const url = env.MCORE_REGISTRO_URL || `https://github.com/${repo}.git`;
  let r = git(['clone', '--depth', '1', '--filter=blob:none', '--no-checkout', '--branch', branch, url, 'r']);
  const nova = r.status !== 0;
  if (nova) r = git(['clone', '--depth', '1', '--filter=blob:none', '--no-checkout', url, 'r']);
  if (r.status !== 0) throw Error('clone falhou: ' + semSegredo(r.stderr));
  const w = join(tmp, 'r');
  git(['sparse-checkout', 'set', '--no-cone', '/registro/agentes/STATUS.json'], w);
  git(['checkout', '-q', nova ? 'HEAD' : branch], w);
  if (nova) git(['checkout', '-q', '-b', branch], w);
  mkdirSync(join(w, 'registro/agentes'), {recursive: true});
  writeFileSync(join(w, 'registro/agentes/STATUS.json'), JSON.stringify(saude, null, 2) + '\n');
  git(['add', 'registro/agentes/STATUS.json'], w);
  const msg = `Saúde: diretor ${saude.diretor}, censo ${saude.censo}, agentes ${saude.agentes}${saude.pausa ? ` (${saude.pausa})` : ''} [skip ci]`;
  r = git(['-c', 'user.name=shanti-agentes-ia', '-c', 'user.email=agentes@users.noreply.github.com', 'commit', '-q', '-m', msg], w);
  if (r.status !== 0) throw Error('commit falhou: ' + semSegredo(r.stderr || r.stdout));
  r = git(['push', '-q', 'origin', `HEAD:refs/heads/${branch}`], w);
  if (r.status !== 0) throw Error('push falhou: ' + semSegredo(r.stderr));
  console.log('SHANTI_SAUDE_PUBLICADA ' + JSON.stringify({repo, branch, arquivo: 'registro/agentes/STATUS.json'}));
} catch (e) {
  console.log('SHANTI_SAUDE_PUBLICACAO_FALHOU ' + JSON.stringify({erro: semSegredo(e.message || e)}));
} finally { rmSync(tmp, {recursive: true, force: true}); }
