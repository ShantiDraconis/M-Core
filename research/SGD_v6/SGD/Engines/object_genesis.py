from fractions import Fraction as F
def basis_vectors(n):
    if n<0:raise ValueError("negative dimension")
    return tuple(tuple(F(i==j) for j in range(n)) for i in range(n))
