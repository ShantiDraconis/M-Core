import json,re,collections
idx=[]
for f in ['idx_M-Core.json','idx_M-private.json','idx_M-Navier-Stokes.json','idx_branches.json']:
    idx+=json.load(open(f))
tok=re.compile(r"[A-Za-z_\u0370-\u03ff\u1d00-\u1dbf\u2070-\u209f\u2100-\u214f][\w.'\u0370-\u03ff\u2070-\u209f₀-₉]*|\d+|\S")
def toks(s): return tok.findall(' '.join(s.split()))
def key(s):  # last components of identifiers
    return tuple(t.split('.')[-1] if re.match(r'[A-Za-z_]',t) else t for t in toks(s))
def compat(a,b):
    ta,tb=toks(a),toks(b)
    if len(ta)!=len(tb): return False
    for x,y in zip(ta,tb):
        if x==y: continue
        if re.match(r'[A-Za-z_]',x) and re.match(r'[A-Za-z_]',y) and (x.endswith('.'+y) or y.endswith('.'+x)): continue
        return False
    return True
byk=collections.defaultdict(list)
for d in idx:
    if d['kind'] in('theorem','lemma','instance') and not d['args'] and not d['sorry'] and d['type']:
        byk[key(d['type'])].append(d)
def candidatos(h,consumer=None):
    out=[]
    for d in byk.get(key(h),[]):
        if compat(h,d['type']):
            c=dict(d); c['mesmo_que_consumidor']= bool(consumer) and (consumer.endswith(d['name']) or d['name'].endswith(consumer.split('.')[-1]))
            out.append(c)
    return out
