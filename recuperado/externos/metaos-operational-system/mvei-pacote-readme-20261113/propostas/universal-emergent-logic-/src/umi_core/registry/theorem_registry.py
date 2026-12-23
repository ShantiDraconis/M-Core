from dataclasses import dataclass
from typing import List, Dict


@dataclass(frozen=True)
class Theorem:
    identifier: str
    name: str
    role: str
    depends_on: List[str]


FOUNDATIONAL_THEOREMS: List[Theorem] = [
    Theorem("T01", "Invariant existence", "I is well-defined", []),
    Theorem("T02", "Scale independence", "Admissible scales preserve I", ["T01"]),
    Theorem("T03", "Topological stability", "Perturbations of O keep I", ["T01", "T02"]),
    Theorem("T04", "Renormalization equivalence", "Admissible R give equivalent I", ["T01", "T02"]),
    Theorem("T05", "Projection stability", "Finite projections preserve structure", ["T01", "T03"]),
    Theorem("T06", "Gap well-definedness", "Gap is intrinsic", ["T03"]),
    Theorem("T07", "Compactification of infinity", "Blow-ups become compact points", ["T03"]),
    Theorem("T08", "Universality of invariants", "Different problems share I-types", ["T02", "T04"]),
    Theorem("T09", "Admissibility theorem", "Characterizes valid O and R", ["T01", "T04"]),
    Theorem("T10", "Transfer of limits", "Swap limits, projections, renormalizations", ["T02", "T07"]),
    Theorem("T11", "No hidden scale", "No uncontrolled dependencies", ["T02", "T09"]),
    Theorem("T12", "Structural completeness", "All conjectures reduce to I", ["T03", "T08", "T10", "T11"]),
]

THEOREM_INDEX: Dict[str, Theorem] = {theorem.identifier: theorem for theorem in FOUNDATIONAL_THEOREMS}


def get_theorem(identifier: str) -> Theorem:
    return THEOREM_INDEX[identifier]
