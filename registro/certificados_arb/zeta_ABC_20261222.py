from flint import acb, arb, ctx
import json, mpmath as mp
ctx.prec=200
out={}
# (B) primeiro zero: contagem N(T) rigorosa, troca de sinal de Z(t), bola do zero
N=arb.zeta_nzeros(arb(14.5)); out['B_N(14.5)']=str(N)
def Z(t):
    t=arb(t); s=acb(arb(0.5),t)
    th=(acb(arb(0.25),t/2).lgamma()).imag - t/2*arb.pi().log()
    v=(acb(0,th).exp()*s.zeta())
    return v
za,zb=Z('14.13'),Z('14.14')
out['B_Z(14.13)']=str(za.real); out['B_Z(14.14)']=str(zb.real)
out['B_sinais_opostos']= bool((za.real<0 and zb.real>0) or (za.real>0 and zb.real<0))
out['B_zeta_zero_1']=str(acb.zeta_zero(1))
# (C) zero de P50
mp.mp.dps=40
P=lambda s: mp.fsum(mp.power(n,-s) for n in range(1,51))
zt=mp.findroot(P,mp.mpc(0.7516841,14.0513809))
out['C_aprox']=[str(zt.real),str(zt.imag)]
c=acb(arb(str(zt.real)),arb(str(zt.imag)))
r=arb('1e-6')
def Pa(s): return sum((acb(n)**(-s) for n in range(1,51)),acb(0))
def Pd(s): return sum((-(arb(n).log())*acb(n)**(-s) for n in range(1,51)),acb(0))
def Pdd(s): return sum(((arb(n).log())**2*acb(n)**(-s) for n in range(1,51)),acb(0))
D=acb(arb(str(zt.real),r),arb(str(zt.imag),r))   # quadrado que contém o disco de raio r
p0=abs(Pa(c)); p1=abs(Pd(c)); p2=abs(Pdd(D))
lhs=p0+p2*r*r/2; rhs=p1*r
out['C_|P(c)|']=str(p0); out['C_|P\'(c)|']=str(p1); out['C_sup|P\'\'|_D']=str(p2)
out['C_rouche']=bool(lhs<rhs)   # exatamente um zero (simples) de P50 no disco |z-c|<r
zD=D.zeta(); out['C_zeta_em_D']=str(zD)
lo=abs(zD).lower(); out['C_|zeta|_min_D']=str(lo)
out['C_zeta_nao_nula_em_D']=bool(lo>0)
out['C_Re_min_D']=str(D.real.lower()); out['C_fora_da_linha']=bool(D.real.lower()>arb('0.5'))
out['prec_bits']=200; out['flint']=__import__('flint').__version__
print(json.dumps(out,indent=1)); json.dump(out,open('/tmp/arbcert/cert.json','w'),indent=1)
