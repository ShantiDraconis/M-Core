import json, math, sys
from mpmath import mp, findroot
mp.dps=40
eps=mp.mpf('1e-85')   # margem para o arredondamento decimal das extremidades impressas
d=json.load(open(sys.argv[1])); L=d['linhas']
first=lambda t: mp.mpf(t.strip('[]').split(',')[0]); last=lambda t: mp.mpf(t.strip('[]').split(',')[-1])
D={r['N']:(first(r['D_lo'])-eps,last(r['D_hi'])+eps) for r in L}
A={r['N']:(first(r['a_lo'])-eps,last(r['a_hi'])+eps) for r in L if 'a_lo' in r}
out={}
w=max(D[n][1]-D[n][0] for n in D); print('largura máx de D_N', mp.nstr(w,3))
for n in [1,2,3,4,5,10,20,50,100,150,200]: print(n, mp.nstr(D[n][0],25))
neg=[n for n in A if A[n][1] <= 0]; zero=[n for n in A if A[n][0] <= 0 <= A[n][1]]
print('a_N ≤ 0 certificado:', neg, ' a_N com 0 no intervalo:', zero)
NL={n:(A[n][0]*n*mp.log(n), A[n][1]*n*mp.log(n)) for n in A if n>=2}
small=sorted(NL,key=lambda n:NL[n][0])[:12]; print('menores N log N a_N:', [(n, mp.nstr(NL[n][0],4)) for n in small])
big=sorted(NL,key=lambda n:-NL[n][0])[:6]; print('maiores:', [(n, mp.nstr(NL[n][0],4)) for n in big])
for lo,hi in [(2,25),(25,50),(50,100),(100,150),(150,200)]:
    v=[NL[n][0] for n in NL if lo<=n<hi]; print('bloco',lo,hi,'média',mp.nstr(sum(v)/len(v),4),'mín',mp.nstr(min(v),4),'máx',mp.nstr(max(v),4))
C=2+mp.euler-mp.log(4*mp.pi); print('C_RH=2+γ−log4π', mp.nstr(C,15))
for n in [50,100,150,200]: print(n,'D_N·log N', mp.nstr(D[n][0]*mp.log(n),10), 'razão a C_RH', mp.nstr(D[n][0]*mp.log(n)/C,6))
T=1/D[200][1]; print('1/D200+', mp.nstr(T,12))
s=findroot(lambda s:(1-s)**3-(2*s-1)**2, 0.7); K=1/(2*s-1)+1/(1-s)**2
print('piso de energia (#429): σ*',mp.nstr(s,12),'K_min',mp.nstr(K,12),'raio excluído máx', mp.nstr(mp.sqrt(T/K),12))
f=lambda s:(1/mp.sqrt(2*s-1)+1/(1-s)); s2=findroot(lambda s: mp.diff(f,s), 0.7)
print('piso m(ρ)² (main): σ*', mp.nstr(s2,12), 'raio máx', mp.nstr(mp.sqrt(T)/f(s2),12))
for sg in ['0.55','0.6','0.65','0.7','0.75','0.8','0.9','0.95','0.99']:
    sg=mp.mpf(sg); K=1/(2*sg-1)+1/(1-sg)**2; print('σ',sg,'energia |ρ| <', mp.nstr(mp.sqrt(T/K),8),' m: |ρ| <', mp.nstr(mp.sqrt(T)/f(sg),8))
