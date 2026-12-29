import json,re,sys
L=json.load(open('/home/claude/work/iffs.json'))
KD=json.load(open('registro/KERNEL_DELTA.json'))
comp=set()
for k,v in (KD.get('modulos') or KD.get('entradas') or {}).items() if isinstance(KD.get('modulos') or KD.get('entradas'),dict) else []:
    if (v.get('estado') if isinstance(v,dict) else v)=='COMPILADO': comp.add(k)
PROV={'RH_Edrei':'ATK.MapaLacunas.rh_edrei','CookLevin':'ATK.CookLevinFinal.cookLevin','FielL2':'ATK.ModeloPNP.fielL2','PisoPonderado':'ATK.DescargaCondicionais.pisoPonderado','RecLagarias':'ATK.DescargaCondicionais.recLagarias','RecMonotonia':'ATK.DescargaCondicionais.recMonotonia','PonteDeBruijnNewman':'ATK.N7TerminalReplay.standard_bridge','MordellWeil':'ATK.MordellWeilGeral.mordellWeil','MordellWeilFraco':'ATK.MordellWeilGeral.mordellWeilFraco','ZeroLivreAcima':'ATK.QuasiRiemann.zeroLivre_um (θ=1)'}
ABERTAS={'FermatLastTheorem','DarmonMerel','Modularidade','EnstrofiaGlobal','NecessidadeRH','QuasiRH','KnownCases','GrossZagierKolyvagin','PonteRodgersTao','DeBruijnNaoVazio','NewmanLimitado','DeBruijnFechado','TransporteBDN','hCriterion','RiemannHypothesis'}
PARAM=re.compile(r'Model|Models|Transcodificadores|SidedSpec|Lang|ℝ|Prop\b|Set ')
def binders(h):
    out=[];d=0;cur=''
    for ch in h:
        if ch in '({[⦃':
            if d==0: cur=''
            else: cur+=ch
            d+=1
        elif ch in ')}]⦄':
            d-=1
            if d==0: out.append(cur.strip())
            else: cur+=ch
        elif d>0: cur+=ch
    return out
arestas=[]
for x in L:
    ab=[];desc=[];lado=[]
    for b in binders(x['hip']):
        if ':' not in b: continue
        nm,ty=b.split(':',1); ty=ty.strip()
        head=re.sub(r'^(ATK\.[\w.]*\.)','',ty).split()[0] if ty else ''
        head=head.split('.')[-1]
        if head in PROV: desc.append(PROV[head])
        elif head in ABERTAS or 'RiemannHypothesis' in ty: ab.append(ty[:80])
        elif PARAM.search(ty) and not any(o in ty for o in '<≤≠∈→'): pass
        else: lado.append(ty[:80])
    num=[t for t in lado if re.fullmatch(r"[0-9/ ()]*[<≤≠][^:]*",t) and not re.search(r"[A-Za-z]{2,}",re.sub(r"\b(δ|σ₀|σ|θ|r|R|T)\b","",t).replace("Teta","XX"))]
    lado_ab=[t for t in lado if t not in num]
    arestas.append({**x,"descarregadas":desc,"abertas":ab,"condicoes_laterais_numericas":num,"condicoes_laterais_abertas":lado_ab,"ativa":not ab and not lado_ab})
def norm(s):
    s=re.sub(r'\bATK\.(Conditional\.\w+\.|\w+\.)?','',s); s=re.sub(r'\s+',' ',s).strip()
    return s
CAMPOS={'rh':['RiemannHypothesis','IsEmpty ZeroFora','RH.produtor'],'beal':['BealConjecture','Beal.produtor'],'nsO3':['ClayStatementA','ObstrucaoNS','EnstrophyAPrioriBound'],'pnp':['PneNP','SATNotInP','produtorO4'],'modularidade':['Modularidade','Continuacao'],'bsdB6':['ponteB6','PecaB6'],'bsdO6':['produtorO6','PecaO6','RankOpen'],'bsdO7':['produtorO7','PecaO7','RefinedOpen'],'hodgeB5':['ponteB5','PecaB5'],'hodgeO5':['produtorO5','PecaO5','HodgeConjecture','ObstrucaoHodge'],'ymB7':['ponteB7','PecaB7'],'ymO8':['produtorO8','PecaO8','ClayYM','ObstrucaoYM'],'final_root':['FINAL_ROOT','Lacunas','Raiz M']}
par={}
def f(a):
    par.setdefault(a,a)
    while par[a]!=a: par[a]=par[par[a]]; a=par[a]
    return a
for e in arestas:
    if e['ativa'] and '∧' not in e['a']+e['b']: par[f(norm(e['a']))]=f(norm(e['b']))
    else: f(norm(e['a'])); f(norm(e['b']))
comps={}
for n in list(par): comps.setdefault(f(n),[]).append(n)
res=[]
for r,ns in comps.items():
    campos=sorted({c for c,ks in CAMPOS.items() for n in ns for k in ks if k in n})
    if not campos: continue
    res.append({"campos":campos,"nos":sorted(ns)})
json.dump({"arestas":arestas,"componentes":res},open(sys.argv[1],'w'),ensure_ascii=False,indent=1)
print(len(arestas),sum(e['ativa'] for e in arestas))
for c in sorted(res,key=lambda c:c['campos']): print(c['campos'],len(c['nos']),c['nos'][:6])
