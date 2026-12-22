import numpy as np, math, json, sys
sys.path.insert(0,'/tmp/lam')
from lambda_cert import mobius
def dist(N,X,kind,chunk=2_000_000):
    mu=mobius(N); lN=math.log(N)
    w=np.array([0.0]+[(1-math.log(k)/lN) if kind=='suave' else 1.0 for k in range(1,N+1)])
    c=-mu.astype(float)*w            # convenção ATK: r = χ − Σ c_k ρ_k
    if kind=='corrigido':
        A=math.fsum(mu[k]/k for k in range(1,N+1)); c[N]+=N*A
    S=math.fsum(c[k]/k for k in range(1,N+1))
    idx=[k for k in range(1,N+1) if c[k]!=0]
    tot=[S*S]; s=1; Iprev=0.0; G2=0.0; cnt=0
    while s<X:
        e=min(X,s+chunk); d=np.zeros(e-s)
        for k in idx: d[(-s)%k::k]+=c[k]
        I=Iprev+np.cumsum(d); Iprev=float(I[-1])
        m=np.arange(s,e,dtype=float); a=1.0+I
        tot.append(math.fsum(a*a/(m*(m+1)) - 2*a*S*np.log1p(1/m) + S*S))
        G=a-S*m; G2+=float(np.sum(G*G-S*G+S*S/3)); cnt+=e-s
        s=e
    P=math.fsum(tot); tail=(G2/cnt)/X
    return dict(N=N,X=X,tipo=kind,S=S,dist2_parcial=P,cauda_estimada=tail,dist2=P+tail,dist2_vezes_lnN=(P+tail)*lN)
out=[]
for arg in sys.argv[1:]:
    N,X=map(int,arg.split(':'))
    for kind in ('mu','corrigido','suave'):
        r=dist(N,X,kind); out.append(r)
        print(N,kind.ljust(9),'‖r‖²≈%.5f'%r['dist2'],'·lnN=%.4f'%r['dist2_vezes_lnN'],'S=%.2e'%r['S'],'cauda≈%.1e'%r['cauda_estimada'],flush=True)
    json.dump(out,open('/tmp/lam/nb_dist.json','w'),indent=1)
