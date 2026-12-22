import numpy as np, math, json, sys
from fractions import Fraction
def mobius(n):
    mu=np.ones(n+1,dtype=np.int64); mu[0]=0
    isp=np.ones(n+1,bool); isp[:2]=False
    for p in range(2,n+1):
        if isp[p]:
            isp[2*p::p]=False
            mu[p::p]*=-1
            mu[p*p::p*p]=0
    return mu
def J2(n):
    j=np.arange(n+1,dtype=float)**2
    isp=np.ones(n+1,bool); isp[:2]=False
    for p in range(2,n+1):
        if isp[p]:
            isp[2*p::p]=False
            j[p::p]*=(1-1/p**2)
    return j
def franel_check(K=24):
    for a in range(1,K+1):
        for b in range(1,K+1):
            L=a*b//math.gcd(a,b)
            s=sum((Fraction(r%a,a)-Fraction(a-1,2*a))*(Fraction(r%b,b)-Fraction(b-1,2*b)) for r in range(L))/L
            if s!=Fraction(math.gcd(a,b)**2-1,12*a*b): return False,(a,b)
    return True,None
def lam(N,X,chunk=2_000_000):
    mu=mobius(N)
    A=sum(Fraction(int(mu[k]),k) for k in range(1,N+1))
    alpha=float(N*A); M=int(mu[1:].sum())
    c=np.array([0.0]+[float(mu[k]) for k in range(1,N+1)]); c[N]-=alpha
    Bbar=1+(M-alpha)/2
    # V_N por Franel/J2
    j2=J2(N); V=0.0
    for d in range(2,N+1):
        s=sum(c[k]/k for k in range(d,N+1,d))
        V+=j2[d]*s*s
    V/=12; Q=Bbar**2+V
    # C_N
    idx=[k for k in range(1,N+1) if c[k]!=0]
    Cn=abs(Bbar)*sum(k*abs(c[k]) for k in idx)
    ca=np.array([abs(c[k]) for k in idx]); ks=np.array(idx)
    s2=0.0
    for i,a in enumerate(idx):
        l=a*ks//np.gcd(a,ks)
        s2+=ca[i]*float(np.dot(ca,l))
    Cn+=s2/3
    # P_N(X) por crivo da diferença
    sq=[k for k in range(1,N+1) if mu[k]!=0]
    I_prev=sum(int(mu[k])*((N-1)//k) for k in sq)   # I(N-1)
    terms=[]; absB=0.0; maxB=0.0
    s=N
    while s<X:
        e=min(X,s+chunk)
        d=np.zeros(e-s,dtype=np.int64)
        for k in sq:
            st=(-s)%k
            d[st::k]+=mu[k]
        I=I_prev+np.cumsum(d); I_prev=int(I[-1])
        m=np.arange(s,e,dtype=np.float64)
        q=np.arange(s,e)//N
        B=1.0-I+alpha*q
        w=1.0/(m*(m+1))
        terms.append(math.fsum(B*B*w))
        absB+=float(np.sum(np.abs(B)*q*w))
        maxB=max(maxB,float(np.max(np.abs(B))))
        s=e
    P=math.fsum(terms)
    err_fp=P*1e-13+2*abs(alpha)*1e-15*absB
    lnN=math.log(N)
    W=P+Q/X; rad=Cn/(X*(X+1))+err_fp
    return dict(N=N,X=X,A_N=float(A),M_N=M,Bbar=Bbar,V_N=V,V_N_sobre_N=V/N,Q_N=Q,C_N=Cn,
                P_N_X=P,W_N=W,W_raio=rad,Lambda=lnN*W,Lambda_raio=lnN*rad,
                Lambda_intervalo=[lnN*(W-rad),lnN*(W+rad)],max_B_ate_X=maxB)
if __name__=='__main__':
    ok,bad=franel_check(int(sys.argv[1]))
    print('Franel exato a,b<=',sys.argv[1],':',ok,bad,flush=True)
    out={'franel_verificado_ate':int(sys.argv[1]),'franel_ok':ok,'casos':[]}
    for arg in sys.argv[2:]:
        N,X=map(int,arg.split(':'))
        r=lam(N,X); out['casos'].append(r)
        print(N,X,'Λ=[%.6f, %.6f]'%tuple(r['Lambda_intervalo']),'W=%.6e±%.1e'%(r['W_N'],r['W_raio']),'V/N=%.5f'%r['V_N_sobre_N'],'C_N=%.3e'%r['C_N'],'maxB=%.2f'%r['max_B_ate_X'],flush=True)
        json.dump(out,open('/tmp/lam/lambda_cert.json','w'),indent=1)
