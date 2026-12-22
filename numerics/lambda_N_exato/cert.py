"""Intervalos certificados de W_N = sum_{m>=N} B_N(m)^2/(m(m+1)) e Lambda_N = W_N ln N.

Toda a aritmetica e exata (Fraction / inteiros), exceto ln N (decimal com 60 digitos,
correctamente arredondado pela especificacao do modulo decimal; margem 1e-50).

Cotas usadas (formalizadas em ATK.EnergiaFranel):
  Q_N = Bbar^2 + V_N                 (energia_periodica, variancia_jordan)
  |T_N(X,H) - Q_N (1/X - 1/(X+H))| <= C_N/(X(X+1))  para todo H   (cauda_exata)
  C_N = |Bbar| sum k|c_k| + (1/3) sum_{a,b} |c_a c_b| mmc(a,b)
"""
import sys, json, subprocess, math, time
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec = 60

def mobius_list(n):
    mu=[1]*(n+1); mu[0]=0
    isp=[True]*(n+1)
    for p in range(2,n+1):
        if isp[p]:
            for m in range(2*p,n+1,p): isp[m]=False
            for m in range(p,n+1,p): mu[m]*=-1
            for m in range(p*p,n+1,p*p): mu[m]=0
    return mu

def J2(n):
    r=n*n; m=n; p=2; res=n*n
    # J2(n) = n^2 prod (1-p^-2)
    ps=[]
    while p*p<=m:
        if m%p==0:
            ps.append(p)
            while m%p==0: m//=p
        p+=1
    if m>1: ps.append(m)
    for p in ps: res = res//(p*p)*(p*p-1)
    return res

def dados(N):
    mu=mobius_list(N)
    A=sum(F(mu[k],k) for k in range(1,N+1))
    alpha=N*A
    c=[F(0)]+[F(mu[k]) for k in range(1,N+1)]
    c[N]-=alpha
    M=sum(mu[1:N+1])
    Bbar=1+F(M,1)/2-alpha/2           # = 1 + (M(N) - N A_N)/2
    V=F(0)
    for d in range(2,N+1):
        s=sum((c[k]/k for k in range(d,N+1,d)),F(0))
        V+=J2(d)*s*s
    V/=12
    Q=Bbar*Bbar+V
    # C_N
    absc=[abs(x) for x in c]
    lin=abs(Bbar)*sum(k*absc[k] for k in range(1,N+1))
    quad=F(0)
    sq=[k for k in range(1,N+1) if absc[k]!=0]
    # sum_{a,b} |c_a||c_b| lcm(a,b): c_k in {-1,0,1} except k=N
    tot=0
    for a in sq:
        if a==N: continue
        for b in sq:
            if b==N: continue
            tot+=a*b//math.gcd(a,b)
    quad=F(tot)
    if absc[N]!=0:
        cross=sum(absc[a]*(a*N//math.gcd(a,N)) for a in sq if a!=N)
        quad+=2*absc[N]*cross+absc[N]*absc[N]*N
    C=lin+quad/3
    K=1+sum(absc[1:])
    return mu,alpha,Bbar,V,Q,C,K,M

def bruto_Q(N):
    """Media periodica exata por enumeracao (so N pequeno)."""
    mu=mobius_list(N); L=1
    for k in range(1,N+1): L=L*k//math.gcd(L,k)
    A=sum(F(mu[k],k) for k in range(1,N+1)); alpha=N*A
    tot=F(0)
    for r in range(L):
        B=1-sum(mu[k]*(r//k) for k in range(1,N+1))+alpha*(r//N)
        tot+=B*B
    return tot/L

def certifica(N, X):
    mu,alpha,Bbar,V,Q,C,K,M=dados(N)
    t=time.time()
    out=subprocess.run(['./psum',str(N),str(X)]+[str(mu[k]) for k in range(1,N+1)],capture_output=True,text=True,check=True).stdout.split()
    dt=time.time()-t
    v=[int(x) for x in out]; S=2**80
    S1=(F(v[0],S),F(v[1],S)); S2=(F(v[2],S),F(v[3],S)); S3=(F(v[4],S),F(v[5],S))
    a2=2*alpha
    t2=(a2*S2[0],a2*S2[1]) if a2>=0 else (a2*S2[1],a2*S2[0])
    Plo=S1[0]+t2[0]+alpha*alpha*S3[0]; Phi=S1[1]+t2[1]+alpha*alpha*S3[1]
    e=C/(X*(X+1))
    Wlo=Plo+Q/X-e; Whi=Phi+Q/X+e
    Wlo=max(Wlo,Plo)  # B^2>=0: a cauda e nao negativa
    lnN=Decimal(N).ln(); eps=Decimal('1e-50')
    Llo=Decimal(Wlo.numerator)/Decimal(Wlo.denominator)*(lnN-eps)
    Lhi=Decimal(Whi.numerator)/Decimal(Whi.denominator)*(lnN+eps)
    f=lambda x: float(x)
    return dict(N=N,X=X,mertens_M=M,alpha_N_A_N=str(alpha) if N<=30 else f(alpha),
                Bbar=f(Bbar),V=f(V),Q=f(Q),C=f(C),K=f(K),
                tail_error_bound=f(e),
                W_lo=f(Wlo),W_hi=f(Whi),
                W_lo_exact=f"{Wlo.numerator}/{Wlo.denominator}" if N<=10 else None,
                Lambda_lo=float(Llo),Lambda_hi=float(Lhi),
                seconds=round(dt,2))

if __name__=='__main__':
    if sys.argv[1]=='check':
        for N in range(2,12):
            mu,alpha,Bbar,V,Q,C,K,M=dados(N)
            assert bruto_Q(N)==Q, N
        print('Q_N = Bbar^2 + V_N confere com a enumeracao exata para N = 2..11')
    else:
        N=int(sys.argv[1]); X=int(sys.argv[2])
        print(json.dumps(certifica(N,X)))
