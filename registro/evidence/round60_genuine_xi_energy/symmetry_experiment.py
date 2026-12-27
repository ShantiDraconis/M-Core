"""Exploratory numerical cross-check; Lean proves symmetry exactly."""
import json
import mpmath as mp
mp.mp.dps=35
def xi(s):
    return s*(s-1)*mp.power(mp.pi,-s/2)*mp.gamma(s/2)*mp.zeta(s)/2
def energy(T,sigma):
    # finite symmetric quadrature, not full integral certification
    n=120; step=mp.mpf(12)/n
    return step*sum((mp.mpf(".5") if j in (-n,n) else 1)*mp.exp(-(j*step/T)**2)*abs(xi(sigma+1j*j*step))**2 for j in range(-n,n+1))
rows=[]
for T in (1,2):
    for s in (mp.mpf(".25"),mp.mpf(".4")):
        a,b=energy(T,s),energy(T,1-s)
        rows.append({"T":T,"sigma":str(s),"energy_truncated":str(a),"reflected":str(b),"difference":str(abs(a-b))})
print(json.dumps({"scope":"finite quadrature; not evidence of RH or convexity","rows":rows},indent=2))
