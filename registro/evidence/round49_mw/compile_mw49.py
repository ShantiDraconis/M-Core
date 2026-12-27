import os,subprocess,pathlib,re,sys
r=pathlib.Path.cwd(); m=r/'mathlib435'; root=r/'mw-round49'; lean=r/'lean/lean-4.35.0-linux/bin/lean'
env=os.environ.copy(); env['LEAN_PATH']=':'.join(map(str,[root,m/'.lake/build/lib/lean']+list(m.glob('.lake/packages/*/.lake/build/lib/lean'))))
def build(module,stack=()):
  if module in stack: raise RuntimeError('cycle '+repr(stack))
  rel=pathlib.Path(*module.split('.'))
  if module.startswith(('ATK.','MCore.','P02.','ClayBSDProof.')): base=root; out=root
  elif module.startswith('Mathlib.'): base=m;out=m/'.lake/build/lib/lean'
  else:
    matches=[p for p in m.glob('.lake/packages/*') if (p/rel.with_suffix('.lean')).exists()]
    if not matches: raise RuntimeError('missing source: '+module)
    base=matches[0];out=base/'.lake/build/lib/lean'
  src=base/rel.with_suffix('.lean'); dest=out/rel.with_suffix('.olean')
  if not src.exists(): raise RuntimeError('missing '+str(src))
  dest.parent.mkdir(parents=True,exist_ok=True)
  for i in range(100):
    p=subprocess.run([str(lean),'--root='+str(base),'-o',str(dest),str(src)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (r/(module.replace('.','_')+'.log')).write_text(p.stdout)
    if p.returncode==0:
      print('PASS',module,flush=True);return
    missing=re.search("of module ([A-Za-z0-9_.'-]+) does not exist",p.stdout)
    if not missing:
      part=re.search(r"failed to open file '([^']+\.olean\.(?:server|private))'",p.stdout)
      if part:
        path=pathlib.Path(part.group(1).split('.olean.')[0])
        for lib in [root,m/'.lake/build/lib/lean']+list(m.glob('.lake/packages/*/.lake/build/lib/lean')):
          if path.is_relative_to(lib): break
        dep='.'.join(path.relative_to(lib).parts)
      else: print(p.stdout[-3500:],flush=True);raise RuntimeError(module)
    else: dep=missing.group(1)
    print('missing',dep,'for',module,flush=True);build(dep,stack+(module,))
  raise RuntimeError('retries')
build(sys.argv[1])
