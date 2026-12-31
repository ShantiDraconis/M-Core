from fractions import Fraction
from .semantic_kernel import Domain,TypedValue,TypedZero
def rational_state(x,origin,orientation="exact",residual=()):
    if isinstance(x,float):raise TypeError("use exact rational input")
    q=Fraction(x)
    return TypedZero(q,Domain.RATIONAL,origin,orientation,"exact",tuple(residual)) if q==0 else TypedValue(q,Domain.RATIONAL,origin,orientation)

def exact_fraction(x):
    if isinstance(x,(float,bool)):raise TypeError("use exact rational input, not float/bool")
    return Fraction(x)
