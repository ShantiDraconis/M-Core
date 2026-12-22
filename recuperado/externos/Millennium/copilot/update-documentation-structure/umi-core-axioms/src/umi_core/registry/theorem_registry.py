from dataclasses import dataclass
from typing import Dict, List, Optional


@dataclass
class Theorem:
    identifier: str
    name: str
    statement: str
    proof_outline: str = ""


def _build_theorems() -> Dict[str, "Theorem"]:
    entries: List[Theorem] = []
    titles = {
        "T01": "Invariant Existence",
        "T02": "Scale Independence",
        "T03": "Topological Stability",
        "T04": "Renormalization Equivalence",
        "T05": "Projection Stability",
        "T06": "Gap Well-Definedness",
        "T07": "Compactification Theorem",
        "T08": "Universality of Invariants",
        "T09": "Admissibility Theorem",
        "T10": "Transfer of Limits",
        "T11": "No Hidden Scale",
        "T12": "Structural Completeness",
    }
    for key, title in titles.items():
        entries.append(
            Theorem(
                identifier=key,
                name=title,
                statement=f"Placeholder statement for {key} - {title}.",
            )
        )
    return {theorem.identifier: theorem for theorem in entries}


THEOREMS: Dict[str, Theorem] = _build_theorems()


def get_theorem(identifier: str) -> Optional[Theorem]:
    return THEOREMS.get(identifier)
