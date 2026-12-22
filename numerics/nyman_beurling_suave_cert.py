import numpy as np, math, json, sys
sys.path.insert(0,__import__('os').path.dirname(__file__))
from lambda_N_moebius_corrigido_cert import mobius, J2
def cert(N,X,chunk=2_000_000):
    mu=mobius(N); lN=math.log(N)
    c=np.zeros(N+1)
    for k in range(1,N+1): c[k]=-mu[k]*(1-math.log(k)/lN)   # r = χ − Σ c_k ρ_k
    S=math.fsum(c[k]/k for k in range(1,N+1))
    idx=[k for k in range(1,N+1) if c[k]!=0]
    EG=1-math.fsum(c[k]*(k-1)/(2*k) for k in idx)
    j2=J2(N); V=0.0
    for d in range(2,N+1):
        s=math.fsum(c[k]/k for k in range(d,N+1,d)); V+=j2[d]*s*s
    V/=12
    ebar=EG**2+V-S*EG+S*S/3
    sk=sum(k*abs(c[k]) for k in idx)
    ca=np.array([abs(c[k]) for k in idx]); ks=np.array(idx); s2=0.0
    for i,a in enumerate(idx): s2+=ca[i]*float(np.dot(ca,a*ks//np.gcd(a,ks)))
    C=(abs(EG)+abs(S)/2)*sk+s2/3
    Hmax=(1+sum(abs(c[k]) for k in idx)+abs(S))**2
    u=2.0**-53; csum=float(sum(abs(c[k]) for k in idx)); Gmax=1+csum
    tot=[S*S]; s=1; errG=0.0; nterm=0; eterm=0.0
    while s<X:
        e=min(X,s+chunk); L=e-s
        d=np.full(L,-S,dtype=np.longdouble)                      # G(m+1)−G(m) = −S + Σ_{k|m+1} c_k
        for k in idx: d[(-(s+1))%k::k]+=c[k]
        G0=1-math.fsum(c[k]*((s%k)/k) for k in idx)   # G(s) exato por fsum
        G=np.empty(L,dtype=np.longdouble); G[0]=G0; G[1:]=np.longdouble(G0)+np.cumsum(d[:-1]); G=G.astype(np.float64)
        m=np.arange(s,e,dtype=float); a=G+S*m
        t1=a*a/(m*(m+1)); t2=2*a*S*np.log1p(1/m)
        tot.append(math.fsum(t1 - t2 + S*S)); eterm+=8*u*float(np.sum(t1+np.abs(t2)+S*S))
        errG=max(errG, L*2*(2.0**-64)*(abs(S)+csum) + 2*u*Gmax); nterm+=L; s=e
    P=math.fsum(tot)
    D=P+ebar/X
    fp=errG*(2*(Gmax+abs(S))*1.65+4*abs(S)*(1+math.log(X))) + eterm
    rad=C/(X*(X+1))+Hmax/X**2+fp
    return dict(N=N,X=X,S=S,EG=EG,V=V,C=C,dist2=D,raio=rad,intervalo=[D-rad,D+rad],dist2_lnN=D*lN,intervalo_lnN=[(D-rad)*lN,(D+rad)*lN])
out=[]
for arg in sys.argv[1:]:
    N,X=map(int,arg.split(':')); r=cert(N,X); out.append(r)
    print(N,X,'‖r‖²∈[%.6f, %.6f]'%tuple(r['intervalo']),'·lnN∈[%.4f, %.4f]'%tuple(r['intervalo_lnN']),'C=%.2e'%r['C'],flush=True)
    json.dump(out,open('/tmp/lam/suave_cert.json','w'),indent=1)
