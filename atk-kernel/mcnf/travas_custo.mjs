// Travas de custo dos agentes (shanti-agentes-ia). Nada aqui contorna recusa do provedor:
// uma recusa ou resposta vazia trava os ciclos até liberação manual.
//
// Arquivos em $MCORE_STATE_DIR:
//   TRAVA_AGENTES.json   presente = nenhuma chamada paga; criado por recusa, saída vazia ou orçamento.
//   gasto/*.json         um registro por chamada paga (tokens e custo estimado pela tabela do modelo).
//   PREVOO_OK.json       impressão (provedores, modelo, chave, executor) que já produziu saída.
// Variáveis:
//   MCORE_ORCAMENTO_USD        teto do gasto acumulado em tokens (obrigatório para provedor pago).
//   MCORE_DESTRAVAR            igual ao id da trava: remove a trava na próxima execução.
//   MCORE_PRECO_ENTRADA_USD_MTOK, MCORE_PRECO_SAIDA_USD_MTOK   preços, se o modelo não estiver na tabela.
import {readFileSync, writeFileSync, existsSync, mkdirSync, readdirSync, renameSync, rmSync} from 'node:fs';
import {join} from 'node:path';
import {createHash, randomBytes} from 'node:crypto';

export const dirEstado = () => process.env.MCORE_STATE_DIR || '/data/agentes';
const caminho = nome => join(dirEstado(), nome);
const lerJson = p => { try { return JSON.parse(readFileSync(p, 'utf8')); } catch { return null; } };
const gravar = (p, obj) => { mkdirSync(join(p, '..'), {recursive: true}); writeFileSync(p + '.tmp', JSON.stringify(obj, null, 2)); renameSync(p + '.tmp', p); };

// USD por milhão de tokens [entrada, saída]. Fonte: tabela de preços da Anthropic (Opus 5.6: 4 / 20).
const TABELA = {'claude-opus-5-6': [4, 20]};
export function precos(modelo) {
  const e = Number(process.env.MCORE_PRECO_ENTRADA_USD_MTOK), s = Number(process.env.MCORE_PRECO_SAIDA_USD_MTOK);
  if (Number.isFinite(e) && e > 0 && Number.isFinite(s) && s > 0) return [e, s];
  return TABELA[modelo] || null;
}
export const custo = (modelo, entrada, saida) => { const p = precos(modelo); return p ? (entrada * p[0] + saida * p[1]) / 1e6 : null; };

export const lerTrava = () => lerJson(caminho('TRAVA_AGENTES.json'));
export function travar(motivo, detalhes = {}) {
  const atual = lerTrava(); if (atual) return atual;
  const t = {id: randomBytes(4).toString('hex'), motivo, ...detalhes, em: new Date().toISOString(),
    liberar: 'defina MCORE_DESTRAVAR com este id no serviço'};
  gravar(caminho('TRAVA_AGENTES.json'), t);
  return t;
}
// Remove a trava só quando MCORE_DESTRAVAR é exatamente o id dela. Ao liberar, exige novo pré-voo.
export function destravarSePedido() {
  const t = lerTrava();
  if (t && process.env.MCORE_DESTRAVAR && process.env.MCORE_DESTRAVAR === t.id) {
    rmSync(caminho('TRAVA_AGENTES.json'), {force: true}); rmSync(caminho('PREVOO_OK.json'), {force: true});
    return t;
  }
  return null;
}

export function gastoTotal() {
  const d = caminho('gasto'); if (!existsSync(d)) return 0;
  return readdirSync(d).filter(f => f.endsWith('.json')).reduce((a, f) => a + (Number(lerJson(join(d, f))?.custo_usd) || 0), 0);
}
export function registrarGasto(reg) {
  const d = caminho('gasto'); mkdirSync(d, {recursive: true});
  gravar(join(d, `${Date.now()}-${randomBytes(3).toString('hex')}.json`), {...reg, em: new Date().toISOString()});
}
export function orcamento() { const o = Number(process.env.MCORE_ORCAMENTO_USD); return Number.isFinite(o) && o >= 0 ? o : null; }

// Impressão do que o pré-voo valida: trocar chave, modelo, provedores ou executor exige um novo pré-voo de 1 pacote.
export function impressao(arquivoExecutor) {
  const e = process.env, h = createHash('sha256');
  h.update(String(e.MCORE_PROVIDERS || e.MCORE_PROVIDER || 'anthropic'));
  h.update('|' + String(e.ANTHROPIC_MODEL || e.MCORE_MODEL || e.OPENAI_MODEL || e.COMPAT_MODEL || e.CLAUDE_CODE_MODEL || ''));
  for (const k of ['ANTHROPIC_API_KEY', 'OPENAI_API_KEY', 'COMPAT_API_KEY', 'CLAUDE_CODE_OAUTH_TOKEN'])
    h.update('|' + createHash('sha256').update(String(e[k] || '')).digest('hex'));
  try { h.update('|' + createHash('sha256').update(readFileSync(arquivoExecutor)).digest('hex')); } catch { h.update('|sem-executor'); }
  return h.digest('hex').slice(0, 16);
}
export const prevooOk = imp => lerJson(caminho('PREVOO_OK.json'))?.impressao === imp;
export const marcarPrevoo = (imp, extra = {}) => gravar(caminho('PREVOO_OK.json'), {impressao: imp, ...extra, em: new Date().toISOString()});
