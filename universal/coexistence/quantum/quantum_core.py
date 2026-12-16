import numpy as np
from itertools import product

I=np.eye(2)
X=np.array([[0,1],[1,0]])
Z=np.diag([1,-1])
H=(X+Z)/np.sqrt(2)
B0=(Z+X)/np.sqrt(2)
B1=(Z-X)/np.sqrt(2)
BELL=np.array([1,0,0,1],complex)/np.sqrt(2)
PRODUCT=np.array([1,0,0,0],complex)
def density(v):
    return np.outer(v,v.conj())
def partial_trace_b(r):
    return np.trace(r.reshape(2,2,2,2),axis1=1,axis2=3)
def partial_transpose(r):
    return r.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
def negativity(r):
    return float(np.maximum(-np.linalg.eigvalsh(partial_transpose(r)),0).sum())
def chsh(r):
    op=np.kron(Z,B0+B1)+np.kron(X,B0-B1)
    return float(np.trace(r@op).real)
def probabilities(r,a,b):
    return np.array([[np.trace(r@np.kron((I+s*a)/2,(I+t*b)/2)).real for t in (1,-1)] for s in (1,-1)])
def relation(r,a,b):
    # T = exclusively equal outcomes; F = exclusively unequal; C = both possible.
    p=probabilities(r,a,b)
    eq=np.trace(p)>1e-10
    neq=p[0,1]+p[1,0]>1e-10
    return 'C' if eq and neq else 'T' if eq else 'F' if neq else None
def schmidt_rank(v):
    return int(np.linalg.matrix_rank(v.reshape(2,2)))
def classical_mix():
    return np.diag([.5,0,0,.5])
def validate_density(r):
    return np.allclose(r,r.conj().T) and np.isclose(np.trace(r),1) and np.linalg.eigvalsh(r).min()>=-1e-10
