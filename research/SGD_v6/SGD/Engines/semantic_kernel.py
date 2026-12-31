"""Typed exact numerical objects. The scalar projection never erases provenance."""
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
class Domain(str,Enum):
    INTEGER="Z"; RATIONAL="Q"; REAL_SYMBOLIC="R_symbolic"; COMPLEX_SYMBOLIC="C_symbolic"
@dataclass(frozen=True)
class TypedValue:
    value: Fraction
    domain: Domain
    origin: str
    orientation: str
@dataclass(frozen=True)
class TypedZero(TypedValue):
    scale: str="exact"
    residual: tuple=()
