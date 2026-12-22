import sys, json, importlib.util
from fractions import Fraction as F
from math import lcm, log, pi
import numpy as np
spec=importlib.util.spec_from_file_location("fe", sys.argv[1]); fe=importlib.util.module_from_spec(spec); spec.loader.exec_module(fe)
g,w=np.polynomial.legendre.leggauss(24); s=(g+1)/2; w=w/2

def gram(N, periods_to=1_200_000):
    L=lcm(*range(1,N+1)); M=(periods_to//L)*L          # celulas [j,j+1], j=1..M-1, mais a cauda
    G=np.array([[1/((k+1)*(l+1)) for l in range(N)] for k in range(N)])  # u em (0,1)
    b=np.zeros(N)
    ks=np.arange(1,N+1)
    for lo in range(1,M,100000):
        j=np.arange(lo,min(M,lo+100000))
        fr=((j[:,None,None]%ks[None,None,:])+s[None,:,None])/ks[None,None,:]
        wt=w[None,:]/(j[:,None]+s[None,:])**2
        b+=np.einsum('jq,jqk->k',wt,fr); G+=np.einsum('jq,jqk,jql->kl',wt,fr,fr,optimize=True)
    # cauda u>M: media sobre um periodo / M
    j=np.arange(0,L); fr=((j[:,None,None]%ks)+s[None,:,None])/ks
    G+=np.einsum('q,jqk,jql->kl',w,fr,fr)/L/M; b+=np.einsum('q,jqk->k',w,fr)/L/M
    return G,b

G,b=gram(6)
gam=0.5772156649015329
print("controle G11 =",round(G[0,0],8),"exato",round(log(2*pi)-gam,8))
print("controle b3  =",round(b[2],8),"exato",round((log(3)+1-gam)/3,8))
rows=fe.witnesses()
print("\nN | limite A42 | residuo real da testemunha A42 | D_N (otimo) | limite certificado J=4000")
out=[]
for r in rows:
    N=r['N']; c=np.array([float(F(x)) for x in r['coefficients']])
    Gn,bn=G[:N,:N],b[:N]
    E=1-2*bn@c+c@Gn@c
    copt=np.linalg.solve(Gn,bn); D=1-bn@copt
    cr=[F(round(x*256),256) for x in copt]
    U=fe.residual_upper(cr,4000)
    assert D<=E+1e-7 and E<=float(F(r['upper_exact']))+1e-7 and D<=float(U)
    print(N,'|',f"{r['upper_decimal_display']:.6f}",'|',f"{E:.6f}",'|',f"{D:.6f}",'|',f"{float(U):.6f}")
    out.append({"N":N,"coef":[str(x) for x in cr],"U":float(U),"D":float(D),"A42":r['upper_decimal_display'],"E":float(E)})
    if N==6: print("\ncoeficientes N=6:",[str(x) for x in cr]); print("U6 < 1/20 ?",U<F(1,20),"| U6 < 3/100 ?",U<F(3,100),"| U6 < 8/25 ?",U<F(8,25))
json.dump(out,open("verifica_a42.json","w"),indent=1)
