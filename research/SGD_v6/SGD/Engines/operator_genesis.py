from .number_genesis import exact_fraction as F
from itertools import product
def matrix(A):
    A=tuple(tuple(F(x) for x in row) for row in A)
    if not A or not A[0] or any(len(r)!=len(A[0]) for r in A):raise ValueError("matrix shape")
    return A
def apply(A,x):
    A=matrix(A);v=tuple(F(y) for y in x)
    if len(v)!=len(A[0]):raise ValueError("dimension")
    return tuple(sum((a*b for a,b in zip(row,v)),F(0)) for row in A)
def compose(A,B):
    A=matrix(A);B=matrix(B)
    if len(A[0])!=len(B):raise ValueError("dimension")
    return tuple(tuple(sum((row[k]*B[k][j] for k in range(len(B))),F(0)) for j in range(len(B[0]))) for row in A)
def generate_matrices(n,m,entries):
    if n<1 or m<1:raise ValueError("shape")
    for v in product(tuple(F(x) for x in entries),repeat=n*m):yield tuple(v[i*m:(i+1)*m] for i in range(n))
