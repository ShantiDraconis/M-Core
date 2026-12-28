"""Optional overlay of today's kernel state on the pinned registry (used by gen_solucoes.py and gen_secao2.py).

Set MCORE_ESTADOS to papers/mapa-enunciados/MAPA_ENUNCIADOS.json and MCORE_STATE_PIN to the commit whose
registro/GLOBAL_STATE.json gives the obligation states. Without them the generators print the pinned
registry unchanged. The overlay only ever weakens a state: a registry VERIFIED or CLOSED_MATH whose
declaration no longer has a matching audit record (file changed after the audit, or compiled without
an axiom print) is printed as the map's state; nothing is promoted.
"""
import json, os, subprocess

OK = ('VERIFIED', 'CLOSED_MATH')
WEAK = ('VERIFICATION_REQUIRED', 'PROOF_REQUIRED')


def load(root):
    path, pin = os.environ.get('MCORE_ESTADOS'), os.environ.get('MCORE_STATE_PIN')
    if not path or not pin:
        return None
    M = json.load(open(path, encoding='utf-8'))
    elo, decl = {}, {}
    for u in M['unidades']:
        for l in u['lean']:
            v = (l['estado'], l.get('evidencia', ''))
            if l.get('elo'):
                elo[l['elo']] = v
            if l.get('declaracao'):
                decl[l['declaracao']] = v
    full = subprocess.run(['git', '-C', root, 'rev-parse', pin], capture_output=True, text=True).stdout.strip()
    gs = json.loads(subprocess.run(['git', '-C', root, 'show', f'{full}:registro/GLOBAL_STATE.json'],
                                   capture_output=True).stdout.decode('utf-8'))
    return {'commit': full, 'mapa': M['commit'], 'elo': elo, 'decl': decl, 'gs': gs}


def reason(ev, lang='en'):
    if 'COMPILADO_CONTEUDO_ATUAL' in ev:
        return {'en': 'the source changed after the axiom audit; it compiled again on the current source (replay of 26 Dec 2026) but no axiom print is recorded yet',
                'pt': 'a fonte mudou depois da auditoria de axiomas; compilou de novo no conteúdo atual (replay de 26/12/2026), mas ainda sem #print axioms'}[lang]
    if 'mudou' in ev:
        return {'en': 'the source changed after the axiom audit; re-verification pending',
                'pt': 'a fonte mudou depois da auditoria de axiomas; reverificação pendente'}[lang]
    return {'en': 'no audit record for the current source', 'pt': 'sem registro de auditoria para a fonte atual'}[lang]


def link_state(H, e):
    """(state, reason_en, reason_pt) for a registry link e, after the overlay."""
    reg = e['estado']
    if not H:
        return reg, None, None
    m = H['elo'].get(e['id']) or H['decl'].get(e['nome'])
    if m and reg in OK and m[0] in WEAK:
        return m[0], reason(m[1], 'en'), reason(m[1], 'pt')
    return reg, None, None


def decl_state(H, name, default):
    if not H or name not in H['decl']:
        return default
    return H['decl'][name][0]
