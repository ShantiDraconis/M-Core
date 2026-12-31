from dataclasses import dataclass
from .parameter_engine import solve_affine
from .operator_genesis import apply
@dataclass(frozen=True)
class FiniteWitness:
    point:tuple
    degrees_of_freedom:tuple
def linear_witness(A,b):
    s=solve_affine(A,b)
    if s.status!="AFFINE":return None
    assert apply(A,s.particular)==tuple(b)
    return FiniteWitness(s.particular,s.nullspace)
