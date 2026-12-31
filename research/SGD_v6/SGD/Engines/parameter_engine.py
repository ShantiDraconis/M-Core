"""Exact affine RREF. Free parameters are represented, never arbitrarily fixed."""
from dataclasses import dataclass
from .number_genesis import exact_fraction as F
@dataclass(frozen=True)
class AffineSolution:
    status:str
    particular:tuple=()
    nullspace:tuple=()
    contradiction:tuple=()
def solve_affine(A,b,n=None):
    if len(A)!=len(b):raise ValueError("shape")
    n=len(A[0]) if A else (0 if n is None else n)
    if any(len(row)!=n for row in A):raise ValueError("shape")
    M=[[F(x) for x in row]+[F(y)] for row,y in zip(A,b)]
    pivots=[];r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None:continue
        M[r],M[p]=M[p],M[r];v=M[r][c];M[r]=[x/v for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                v=M[i][c];M[i]=[a-v*z for a,z in zip(M[i],M[r])]
        pivots.append(c);r+=1
    for row in M:
        if not any(row[:-1]) and row[-1]:return AffineSolution("INCONSISTENT",contradiction=tuple(row))
    free=[i for i in range(n) if i not in pivots];p=[F(0)]*n
    for i,c in enumerate(pivots):p[c]=M[i][-1]
    N=[]
    for f in free:
        v=[F(0)]*n;v[f]=F(1)
        for i,c in enumerate(pivots):v[c]=-M[i][f]
        N.append(tuple(v))
    return AffineSolution("AFFINE",tuple(p),tuple(N))
