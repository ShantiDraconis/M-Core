import os, re, sys, json, collections
K = sys.argv[1]  # pasta atk-kernel
OUT = sys.argv[2]
def sem_com(s):
    out, i, d, n = [], 0, 0, len(s)
    while i < n:
        if s.startswith('/-', i): d += 1; i += 2; continue
        if d and s.startswith('-/', i): d -= 1; i += 2; continue
        if d: i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = n if j < 0 else j; continue
        out.append(s[i]); i += 1
    return ''.join(out)
mods = {}
for dp, dn, fn in os.walk(K):
    if '.lake' in dp: continue
    for f in fn:
        if f.endswith('.lean'):
            p = os.path.join(dp, f); rel = os.path.relpath(p, K)[:-5]
            mod = rel.replace(os.sep, '.')
            if mod.startswith('FINAL_ROOT.'): mod = mod[len('FINAL_ROOT.'):]
            mods[mod] = p
info = {}
for m, p in mods.items():
    s = sem_com(open(p, encoding='utf-8', errors='replace').read())
    imps = re.findall(r'^import\s+(\S+)', s, re.M)
    marks = {
        'sorry': len(re.findall(r'\bsorry\b', s)), 'admit': len(re.findall(r'\badmit\b', s)),
        'axiom': re.findall(r'^[ \t]*(?:private[ \t]+|protected[ \t]+)?axiom[ \t]+(\S+)', s, re.M),
        'native_decide': len(re.findall(r'\bnative_decide\b', s)),
        'implemented_by': len(re.findall(r'implemented_by', s)), 'extern': len(re.findall(r'@\[extern', s)),
        'unsafe': len(re.findall(r'^\s*unsafe\b', s, re.M)), 'ofReduceBool': len(re.findall(r'ofReduceBool', s))}
    info[m] = {'imports': imps, 'marks': marks, 'arquivo': os.path.relpath(p, K)}
def fecho(root):
    seen, st = set(), [root]
    while st:
        m = st.pop()
        if m in seen or m not in info: continue
        seen.add(m); st.extend(info[m]['imports'])
    return seen
raizes = [r for r in ['ATK', 'ATKExtra', 'ATKExterno', 'ATKClosureAudit', 'FINAL_ROOT'] if r in info]
res = {}
for r in raizes:
    F = fecho(r)
    tot = collections.Counter(); onde = collections.defaultdict(list)
    for m in F:
        mk = info[m]['marks']
        for k in ('sorry', 'admit', 'native_decide', 'implemented_by', 'extern', 'unsafe', 'ofReduceBool'):
            if mk[k]: tot[k] += mk[k]; onde[k].append(info[m]['arquivo'])
        if mk['axiom']: tot['axiom'] += len(mk['axiom']); onde['axiom'].append({'arquivo': info[m]['arquivo'], 'axiomas': mk['axiom']})
    externos = sorted(set(i for m in F for i in info[m]['imports'] if i not in info and not i.startswith(('Mathlib', 'Lean', 'Init', 'Std', 'Batteries', 'Aesop', 'Qq', 'ProofWidgets', 'Plausible', 'ImportGraph', 'LeanSearchClient'))))
    res[r] = {'modulos_no_fecho': len(F), 'marcadores': dict(tot), 'onde': {k: v[:40] for k, v in onde.items()}, 'imports_externos_nao_mathlib': externos}
json.dump(res, open(OUT, 'w'), ensure_ascii=False, indent=1)
for r, v in res.items():
    print(r, v['modulos_no_fecho'], 'módulos;', v['marcadores'], '; externos:', v['imports_externos_nao_mathlib'][:8])
