import numpy as np, mpmath as mp, json, sys
B2,B4=1/6,-1/30
def F(N,S,mode):
    n=np.arange(1,N+1,dtype=float); ln=np.log(n); lN=np.log(N)
    if mode=='kernel':
        return np.exp(-np.outer(S,ln)).sum(1)+np.exp((1-S)*lN)/(S-1)
    E=np.exp(-np.outer(S,ln[:-1])).sum(1); a=np.exp(-S*lN)
    return E+N*a/(S-1)+a/2+B2/2*S*a/N+B4/24*S*(S+1)*(S+2)*a/N**3
def zeros(N,T,mode):
    sig=np.linspace(0.03,0.97,13); t=np.arange(0.5,T,0.2)
    S=(sig[:,None]+1j*t[None,:]).ravel(); h=1e-7
    with np.errstate(all='ignore'):
        for _ in range(80):
            f=F(N,S,mode); fp=(F(N,S+h,mode)-f)/h
            S=S-f/fp; S=np.where(np.isfinite(S),S,0.5+1j*1e6)
        f=F(N,S,mode)
    ok=(np.abs(f)<1e-9)&(S.real>0)&(S.real<1)&(S.imag>0.3)&(S.imag<T)
    Z=[]
    for z in S[ok]:
        if all(abs(z-w)>1e-6 for w in Z): Z.append(z)
    return sorted(Z,key=lambda z:z.imag)
T=float(sys.argv[1]); mode=sys.argv[2]
gam=[]; k=1
while True:
    g=float(mp.zetazero(k).imag)
    if g>T: break
    gam.append(g); k+=1
out={'gammas':gam,'modo':mode,'N':{}}
for N in [int(a) for a in sys.argv[3:]]:
    Z=zeros(N,T,mode); perto=[]; art=[]
    for g in gam:
        z=min(Z,key=lambda z:abs(z-(0.5+1j*g))) if Z else None
        perto.append([g, None if z is None else z.real-0.5, None if z is None else abs(z-(0.5+1j*g))])
    for z in Z:
        if min(abs(z-(0.5+1j*g)) for g in gam)>0.5:
            art.append([z.real,z.imag,float(abs(mp.zeta(mp.mpc(z.real,z.imag))))])
    out['N'][N]={'perto_dos_zeros':perto,'artefatos':art}
    print(N,'max|σ-½| perto dos zeros=%.2e'%max(abs(p[1]) for p in perto if p[1] is not None),
          'artefatos',len(art),[(round(a,3),round(b,2),round(c,3)) for a,b,c in art][:6],flush=True)
json.dump(out,open('/tmp/zt/hurwitz_%s_T%d.json'%(mode,int(T)),'w'),indent=1)
