from .operator_genesis import apply
from .invariant_engine import linear_invariants
def candidate_conservation_laws(A):
    """Generate rational linear conservation laws as vectors in the left fixed space."""
    return tuple({"coefficients":v,"status":"EXACT_FINITE_LINEAR_ALGEBRA","condition":"v^T A=v^T"} for v in linear_invariants(A))
