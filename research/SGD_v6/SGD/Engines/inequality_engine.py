"""Finite exact PSD and nonnegative transfer certificates, not infinite-domain bounds."""
from dataclasses import dataclass
from itertools import combinations
from fractions import Fraction as F
from .operator_genesis import matrix
def determinant(A):
    M=[list(r) for r in matrix(A)];n=len(M)
    if len(M[0])!=n:raise ValueError("square")
    z=F(1)
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]),None)
        if p is None:return F(0)
        if p!=c:M[c],M[p]=M[p],M[c];z=-z
        v=M[c][c];z*=v
        for i in range(c+1,n):
            k=M[i][c]/v;M[i]=[a-k*b for a,b in zip(M[i],M[c])]
    return z
@dataclass(frozen=True)
class PSDCheck:
    valid:bool
    minors:tuple
def psd_principal_minors(A):
    A=matrix(A);n=len(A)
    if len(A[0])!=n or any(A[i][j]!=A[j][i] for i in range(n) for j in range(n)):raise ValueError("symmetric square matrix required")
    minors=tuple((I,determinant([[A[i][j] for j in I] for i in I])) for k in range(1,n+1) for I in combinations(range(n),k))
    return PSDCheck(all(x>=0 for _,x in minors),minors)
def column_sum_bound(A):
    A=matrix(A)
    if any(x<0 for row in A for x in row):raise ValueError("nonnegative matrix")
    return max(sum((row[j] for row in A),F(0)) for j in range(len(A[0])))
