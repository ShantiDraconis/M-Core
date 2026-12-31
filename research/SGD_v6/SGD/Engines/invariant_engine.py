from .operator_genesis import matrix
from .parameter_engine import solve_affine
def linear_invariants(A):
    A=matrix(A);n=len(A)
    if len(A[0])!=n:raise ValueError("square")
    M=[[A[j][i]-(i==j) for j in range(n)] for i in range(n)]
    return solve_affine(M,[0]*n).nullspace
