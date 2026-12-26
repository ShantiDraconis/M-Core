"""Fecho de imports dos módulos-alvo do motor, no atk-kernel. Uso: python3 -I fecho_pino.py [ignorado...]
Lê modulos_alvo.txt ao lado deste arquivo; imprime os módulos ATK do fecho, em ordem, sem os que
dependem (direta ou transitivamente) de pacote fora de Lean/Mathlib/ATK (por exemplo a prova externa GRH)."""
import os, re, sys
AQUI = os.path.dirname(os.path.abspath(__file__))
ROOT = os.environ.get('ATK_ROOT', '/src/atk-kernel')
INTERNOS = ('Init', 'Lean', 'Std', 'Mathlib', 'Batteries', 'Aesop', 'Qq', 'ProofWidgets', 'Plausible', 'ATK')
def path(m):
    p = os.path.join(ROOT, m.replace('.', '/') + '.lean')
    return p if os.path.exists(p) else None
def imps(p):
    r = []
    for line in open(p, encoding='utf-8', errors='replace'):
        mm = re.match(r'\s*(public\s+)?import\s+(.+)', line)
        if mm: r += mm.group(2).split('--')[0].split()
    return r
alvos = [l.strip() for l in open(os.path.join(AQUI, 'modulos_alvo.txt')) if l.strip()]
deps, externo = {}, {}
def visita(m):
    if m in deps: return
    p = path(m)
    if not p:
        deps[m] = []; externo[m] = not m.split('.')[0] in INTERNOS; return
    deps[m] = imps(p); externo[m] = False
    for d in deps[m]: visita(d)
for a in alvos: visita(a)
contaminado = {}
def cont(m, pilha=()):
    if m in contaminado: return contaminado[m]
    if m in pilha: return False
    r = externo.get(m, False) or any(cont(d, pilha + (m,)) for d in deps.get(m, []))
    contaminado[m] = r; return r
ok = [m for m in deps if path(m) and not cont(m)]
fora = [m for m in deps if path(m) and cont(m)]
sys.stderr.write(f'fecho {len(ok)} módulos; fora por dependência externa: {fora}\n')
print('\n'.join(sorted(ok)))
