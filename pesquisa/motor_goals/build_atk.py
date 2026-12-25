import json,os,re,subprocess,sys,concurrent.futures as cf,time
ROOT='/home/claude/m-core/atk-kernel'; OUT='/home/claude/atkbuild/out'; LOG='/home/claude/atkbuild/logs'
os.makedirs(LOG,exist_ok=True)
mods=json.load(open(sys.argv[1]))
def path(m): return os.path.join(ROOT,m.replace('.','/')+'.lean')
def imps(m):
    r=[]
    for line in open(path(m),encoding='utf-8'):
        mm=re.match(r'\s*(public\s+)?import\s+(.+)',line)
        if mm: r+=mm.group(2).split()
    return [x for x in r if x in S]
S=set(mods); deps={m:imps(m) for m in mods}
status={}
def build(m):
    o=os.path.join(OUT,m.replace('.','/')+'.olean'); os.makedirs(os.path.dirname(o),exist_ok=True)
    t=time.time()
    if os.path.exists(o) and os.path.exists(o[:-6]+'.ilean') and os.path.getmtime(o)>os.path.getmtime(path(m)): return m,0,0.0
    r=subprocess.run(['lean','-o',o,'-i',o[:-6]+'.ilean',path(m)],capture_output=True,text=True,timeout=3600,cwd=ROOT)
    open(os.path.join(LOG,m+'.log'),'w').write(r.stdout+r.stderr)
    return m,r.returncode,time.time()-t
pending=set(mods); running={}
with cf.ThreadPoolExecutor(int(sys.argv[2]) if len(sys.argv)>2 else 4) as ex:
    while pending or running:
        for m in list(pending):
            ds=deps[m]
            if any(status.get(d) not in (0,None) or (d in status and status[d]!=0) for d in ds if d in status) or any(status.get(d)=='skip' for d in ds):
                status[m]='skip'; pending.discard(m); continue
            if all(status.get(d)==0 for d in ds):
                running[ex.submit(build,m)]=m; pending.discard(m)
        if not running: 
            for m in pending: status[m]='skip'
            break
        done,_=cf.wait(list(running),return_when=cf.FIRST_COMPLETED)
        for f in done:
            m,rc,dt=f.result(); status[m]=rc; del running[f]
            print(('OK ' if rc==0 else 'ERR'),m,round(dt,1),flush=True)
json.dump(status,open('/home/claude/atkbuild/status.json','w'),indent=0)
c={};[c.__setitem__(str(v),c.get(str(v),0)+1) for v in status.values()];print(c)
