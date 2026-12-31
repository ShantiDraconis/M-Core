import os, re, sys, json, hashlib, collections
RAIZ = sys.argv[1]; OUT = sys.argv[2]
KINDS = r'(theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque)'
DECL = re.compile(r'^[ \t]*(?:@\[[^\]]*\][ \t\n]*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)[ \t]+)*' + KINDS + r'[ \t]+([^\s:(\[{]+)', re.M)
def sem_comentarios(s):
    out, i, depth, n = [], 0, 0, len(s)
    while i < n:
        if s.startswith('/-', i): depth += 1; i += 2; continue
        if depth and s.startswith('-/', i): depth -= 1; i += 2; continue
        if depth: i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = n if j < 0 else j; continue
        out.append(s[i]); i += 1
    return ''.join(out)
def norm(t): return ' '.join(t.split())
decls = []; flags = collections.Counter(); arquivos = 0
for repo in sorted(os.listdir(RAIZ)):
    for dp, dn, fn in os.walk(os.path.join(RAIZ, repo)):
        if '.lake' in dp.split(os.sep) or '/.git' in dp: continue
        for f in fn:
            if not f.endswith('.lean'): continue
            p = os.path.join(dp, f); arquivos += 1
            try: raw = open(p, encoding='utf-8', errors='replace').read()
            except Exception: continue
            s = sem_comentarios(raw)
            flags['sorry'] += len(re.findall(r'\bsorry\b', s)); flags['admit'] += len(re.findall(r'\badmit\b', s))
            flags['native_decide'] += len(re.findall(r'\bnative_decide\b', s))
            # namespaces por posição
            ns_events = [(m.start(), m.group(1), m.group(2)) for m in re.finditer(r'^[ \t]*(namespace|end)[ \t]+([\w.]+)', s, re.M)]
            ms = list(DECL.finditer(s))
            for k, m in enumerate(ms):
                stack = []
                for pos, ev, name in ns_events:
                    if pos > m.start(): break
                    if ev == 'namespace': stack.extend(name.split('.'))
                    else:
                        parts = name.split('.')
                        if stack[-len(parts):] == parts: del stack[-len(parts):]
                kind, name = m.group(1), m.group(2)
                fim = ms[k + 1].start() if k + 1 < len(ms) else len(s)
                corpo = s[m.end():fim]
                if kind in ('theorem', 'lemma', 'def', 'abbrev', 'instance', 'opaque'):
                    cut = corpo.find(':=')
                    alt = [x for x in (corpo.find('\n  |'), corpo.find(' where')) if x >= 0]
                    if cut < 0 or (alt and min(alt) < cut): cut = min(alt) if alt else len(corpo)
                    sig = corpo[:cut]
                else:
                    sig = corpo
                full = '.'.join(stack + [name]) if not name.startswith('_root_.') else name[7:]
                decls.append({'repo': repo, 'arquivo': os.path.relpath(p, RAIZ), 'tipo': kind, 'nome': full,
                              'curto': name.split('.')[-1], 'sig': norm(sig)[:2000], 'corpo': norm(corpo)[:4000]})
TEO = {'theorem', 'lemma'}; DEF = {'def', 'abbrev', 'opaque'}; EST = {'structure', 'class', 'inductive'}
por_tipo = collections.Counter(d['tipo'] for d in decls)
nomes = collections.defaultdict(list)
for d in decls: nomes[d['nome']].append(d)
def chave(d): return d['tipo'][:3] + '|' + d['sig']
enunc = collections.defaultdict(list)
for d in decls:
    if d['sig']: enunc[(('T' if d['tipo'] in TEO else d['tipo']), d['sig'])].append(d)
distintos_nome = len(nomes)
distintos_enunciado = len(enunc)
# fundamentos: definições/estruturas/axiomas cujo enunciado+corpo não citam nenhum nome curto definido no projeto
definidos = set(d['curto'] for d in decls if d['tipo'] in DEF | EST | {'axiom'})
tok = re.compile(r"[A-Za-z_][\w']*")
raizes = []
for (k, sig), ds in enunc.items():
    d = ds[0]
    if d['tipo'] not in DEF | EST | {'axiom'}: continue
    refs = set(t for t in tok.findall(d['corpo']) if t in definidos and t != d['curto'])
    if not refs: raizes.append(d)
axiomas = [d for d in decls if d['tipo'] == 'axiom']
ax_dist = {}
for d in axiomas: ax_dist.setdefault(d['sig'], d)
PROB = {'RH': r'riemann|zeta|\bRH\b|xi\b|ZeroFora|BaezDuarte|DN\b', 'Beal': r'beal|fermat|FLT', 'NS': r'navier|stokes|\bNS\b|enstrophy|enstrofia',
        'PNP': r'\bPNP\b|SAT|PvsNP|classeP|PneNP|turing', 'BSD': r'\bBSD\b|elliptic|weierstrass|mordell|LSeries|posto', 'Hodge': r'hodge|cycle|ciclo',
        'YM': r'yang|mills|\bYM\b|osterwalder|wightman|gap'}
fam = collections.Counter()
for (k, sig), ds in enunc.items():
    d = ds[0]; txt = d['nome'] + ' ' + d['sig']
    hit = [p for p, rx in PROB.items() if re.search(rx, txt, re.I)]
    fam[hit[0] if len(hit) == 1 else ('varios' if hit else 'transversal')] += 1
res = {'escopo': 'branch main dos repositórios acessíveis nesta sessão; extração sintática (sem elaborador Lean)',
       'repositorios': sorted(os.listdir(RAIZ)), 'arquivos_lean': arquivos, 'declaracoes_brutas': len(decls),
       'por_tipo': dict(por_tipo), 'distintas_por_nome_qualificado': distintos_nome,
       'distintas_por_enunciado_normalizado': distintos_enunciado,
       'duplicatas_por_enunciado': len(decls) - distintos_enunciado,
       'distintas_por_categoria': dict(collections.Counter(('teorema' if k in ('T',) else ('estrutura' if k in EST else ('axioma' if k == 'axiom' else ('instancia' if k == 'instance' else 'definicao')))) for (k, sig) in enunc)),
       'fundamentos_candidatos': {'criterio': 'definição/estrutura/axioma distinta cujo texto não cita nenhum outro nome definido no projeto (só core/Mathlib)', 'n': len(raizes),
                                   'amostra': [{'nome': d['nome'], 'tipo': d['tipo'], 'repo': d['repo'], 'arquivo': d['arquivo']} for d in raizes[:60]]},
       'axiomas_declarados': {'ocorrencias': len(axiomas), 'distintos': len(ax_dist),
                              'lista': [{'nome': d['nome'], 'repo': d['repo'], 'arquivo': d['arquivo'], 'enunciado': d['sig'][:300]} for d in list(ax_dist.values())[:200]]},
       'marcadores': dict(flags),
       'por_problema_enunciados_distintos': dict(fam),
       'por_repo_declaracoes': dict(collections.Counter(d['repo'] for d in decls)),
       'mais_repetidos': sorted([(len(v), v[0]['nome'], v[0]['tipo']) for v in enunc.values()], reverse=True)[:25]}
json.dump(res, open(OUT, 'w'), ensure_ascii=False, indent=1)
json.dump([{'repo': d['repo'], 'arquivo': d['arquivo'], 'tipo': d['tipo'], 'nome': d['nome'], 'h': hashlib.sha256((d['tipo'] + '|' + d['sig']).encode()).hexdigest()[:16]} for d in decls],
          open(OUT.replace('.json', '_declaracoes.json'), 'w'), ensure_ascii=False)
print(json.dumps({k: v for k, v in res.items() if k not in ('fundamentos_candidatos', 'axiomas_declarados', 'mais_repetidos')}, ensure_ascii=False, indent=1))
print('fundamentos', len(raizes), 'axiomas ocorr', len(axiomas), 'distintos', len(ax_dist))
