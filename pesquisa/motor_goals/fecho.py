import re,os,functools
ROOT='/home/claude/m-core'
SRC=['atk-kernel','atk-kernel/externo','lean']
INTERNOS=('Init','Lean','Std','Mathlib','Batteries','Aesop','Qq','ProofWidgets','Plausible','ImportGraph','LeanSearchClient')
def arq(m):
    for s in SRC:
        p=os.path.join(ROOT,s,m.replace('.','/')+'.lean')
        if os.path.exists(p): return p
@functools.lru_cache(None)
def fecho(m):
    seen=set();ext=set();ax=[];st=[m]
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x)
        if x.startswith(INTERNOS): continue
        p=arq(x)
        if not p: ext.add(x); continue
        s=open(p,errors='replace').read()
        sc=re.sub(r'/-.*?-/','',s,flags=re.S); sc=re.sub(r'--[^\n]*','',sc)
        sc=re.sub(r'"(?:\\.|[^"\\])*"','""',sc)
        if re.search(r'^\s*axiom\s',sc,re.M): ax.append(x)
        if re.search(r'\bsorry\b|\badmit\b',sc): ax.append(x+'(sorry)')
        st+=re.findall(r'^import\s+([\w.]+)',s,re.M)
    return frozenset(seen),frozenset(ext),tuple(ax)
def modulo(path):
    rel=os.path.relpath(path,ROOT)
    for s in sorted(SRC,key=len,reverse=True):
        if rel.startswith(s+'/'): return rel[len(s)+1:-5].replace('/','.')
