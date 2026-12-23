import re,os,sys,json
ROOT='/home/claude/m-core/atk-kernel'
def path(mod):
    p=os.path.join(ROOT,mod.replace('.','/')+'.lean')
    return p if os.path.exists(p) else None
def imports(p):
    out=[]
    for line in open(p,encoding='utf-8'):
        m=re.match(r'\s*(public\s+)?import\s+(.+)',line)
        if m:
            out+= m.group(2).split()
        elif line.strip() and not line.startswith(('import','--','/-','module','prelude','public')) and out: break
    return out
mods=sys.argv[1:]
seen={};ext=set();stack=list(mods)
while stack:
    m=stack.pop()
    if m in seen: continue
    p=path(m)
    if not p: ext.add(m.split('.')[0]); seen[m]=None; continue
    seen[m]=p
    stack+=imports(p)
loc=[m for m,p in seen.items() if p]
print(len(loc),'locais; externos:',sorted(ext))
json.dump(loc,open('/home/claude/motor/closure.json','w'),indent=0)
