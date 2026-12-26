import json,os,re,subprocess,sys,collections,time,hashlib
BASE='/home/claude/shantidraconis'; LEAN='/home/claude/lean/lean-4.19.0-linux/bin/lean'
R=json.load(open('/tmp/wl5.json'))['rows']
REPOS=('mvei-formal-public','atk-p-vs-np-public','atk-math-core-public','atk-beal-public')
def raiz(repo,path):
    d=os.path.dirname(path)
    while True:
        if os.path.exists(os.path.join(BASE,repo,d,'lean-toolchain')): return d
        if d in('','.'): return ''
        d=os.path.dirname(d)
def srcdirs(top):
    for f in ('lakefile.toml','lakefile.lean'):
        p=os.path.join(top,f)
        if os.path.exists(p):
            s=re.findall(r'srcDir\s*:?=\s*"([^"]+)"',open(p).read())
            return sorted(set(s)) or ['.']
    return ['.']
sub=collections.defaultdict(list)
for i,r in enumerate(R):
    if r['validation'] not in('UNVERIFIED','EXACT_CANDIDATE_AWAITING_KERNEL') or r['source']['repo'] not in REPOS: continue
    repo=r['source']['repo']; rz=raiz(repo,r['source']['path']); tc=os.path.join(BASE,repo,rz,'lean-toolchain')
    if os.path.exists(tc) and 'v4.19.0' in open(tc).read(): sub[(repo,rz)].append(i)
resumo=json.load(open('/home/claude/casar419/resumo.json')) if os.path.exists('/home/claude/casar419/resumo.json') else []
feitos={(x['repo'],x['subprojeto']) for x in resumo}
for (repo,rz),rows in sorted(sub.items(),key=lambda x:-len(x[1])):
    if (repo,rz) in feitos: continue
    top=os.path.join(BASE,repo,rz); sd=srcdirs(top)
    mods={}; raizsrc={}
    for s in sd:
        for a,_,fs in os.walk(os.path.join(top,s)):
            if '.lake' in a: continue
            for f in fs:
                if f.endswith('.lean'):
                    m=os.path.relpath(os.path.join(a,f),os.path.join(top,s))[:-5].replace('/','.')
                    mods.setdefault(m,os.path.join(a,f)); raizsrc.setdefault(m,os.path.join(top,s))
    imps={m:re.findall(r'^import\s+([\w.]+)',open(p,errors='replace').read(),re.M) for m,p in mods.items()}
    ok={}
    def viavel(m,st=()):
        if m in ok: return ok[m]
        if m in st: ok[m]=False; return False
        r=True
        for x in imps.get(m,[]):
            if x.startswith(('Init','Lean','Std')): continue
            if x not in mods or not viavel(x,st+(m,)): r=False;break
        ok[m]=r; return r
    cons_mods=set()
    for i in rows:
        p=os.path.join(BASE,repo,R[i]['source']['path'])
        for m,q in mods.items():
            if q==p: cons_mods.add(m)
    # fecho dos consumidores + todos os módulos viáveis (limite 500)
    alvo=[m for m in mods if viavel(m)]
    if len(alvo)>500: 
        # restringe ao fecho dos consumidores
        fe=set();st=list(cons_mods)
        while st:
            m=st.pop()
            if m in fe or m not in mods: continue
            fe.add(m); st+=imps.get(m,[])
        alvo=[m for m in alvo if m in fe]
    key=hashlib.sha1((repo+rz).encode()).hexdigest()[:10]; B=f'/home/claude/casar419/b/{key}'; os.makedirs(B,exist_ok=True)
    feito={};ordem=[]
    def topo(m):
        if m in feito: return
        feito[m]=None
        for x in imps.get(m,[]):
            if x in mods: topo(x)
        ordem.append(m)
    for m in alvo: topo(m)
    comp=set(); t0=time.time()
    from concurrent.futures import ThreadPoolExecutor
    dep={m:[x for x in imps[m] if x in mods] for m in alvo}
    nivel={}
    def niv(m):
        if m in nivel: return nivel[m]
        nivel[m]=0
        nivel[m]=1+max([niv(x) for x in dep[m] if x in dep]+[-1])
        return nivel[m]
    for m in alvo: niv(m)
    chave={}
    def ch(m):
        if m in chave: return chave[m]
        h=hashlib.sha1(open(mods[m],'rb').read()+m.encode()+''.join(ch(x) for x in dep[m] if x in dep).encode()).hexdigest()
        chave[m]=h; return h
    def compila(m):
        if any(x not in comp for x in dep[m]): return None
        out=os.path.join(B,m.replace('.','/')+'.olean'); os.makedirs(os.path.dirname(out),exist_ok=True)
        if os.path.exists(out): return m
        cache=f'/home/claude/casar419/cache/{ch(m)}.olean'
        if os.path.exists(cache):
            import shutil; shutil.copy(cache,out); return m
        try:
            r=subprocess.run([LEAN,'--root='+raizsrc[m],'-o',out,mods[m]],env=dict(os.environ,LEAN_PATH=B),capture_output=True,text=True,timeout=600)
        except Exception: return None
        if r.returncode==0:
            os.makedirs('/home/claude/casar419/cache',exist_ok=True)
            import shutil; shutil.copy(out,f'/home/claude/casar419/cache/{ch(m)}.olean')
            return m
        return None
    with ThreadPoolExecutor(3) as ex:
        for L in range(0,max(nivel.values(),default=-1)+1):
            for r in ex.map(compila,[m for m in alvo if nivel[m]==L]):
                if r: comp.add(r)
    tsv=os.path.join(B,'entrada.tsv')
    open(tsv,'w').write(''.join(f"{i}\t{R[i]['consumer']}\n" for i in rows))
    roots=sorted({m.split('.')[0] for m in comp})
    run=os.path.join(B,'Run.lean')
    open(run,'w').write('import Busca\n'+''.join(f'import {m}\n' for m in sorted(comp))+f'set_option maxHeartbeats 0 in\n#busca "{tsv}" "{B}/saida.json"\n')
    r=subprocess.run([LEAN,run],env=dict(os.environ,LEAN_PATH=B+':/home/claude/casar419',BUSCA_RAIZES=','.join(roots)),capture_output=True,text=True,timeout=3000)
    st='ok' if r.returncode==0 else ('erro: '+(r.stdout+r.stderr)[-300:])
    resumo.append({'repo':repo,'subprojeto':rz,'linhas':len(rows),'modulos':len(mods),'viaveis_sem_mathlib':len(alvo),'compilados':len(comp),'consumidores_compilados':len(cons_mods&comp),'busca':st,'saida':f'{B}/saida.json','segundos':int(time.time()-t0)})
    print(json.dumps(resumo[-1],ensure_ascii=False)[:400],flush=True)
    json.dump(resumo,open('/home/claude/casar419/resumo.json','w'),ensure_ascii=False,indent=1)
