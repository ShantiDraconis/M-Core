from fractions import Fraction
from .semantic_kernel import TypedValue,TypedZero
def validate_numeric(x):
    return isinstance(x,TypedValue) and isinstance(x.value,Fraction) and bool(x.origin) and bool(x.orientation) and (isinstance(x,TypedZero)==(x.value==0))
