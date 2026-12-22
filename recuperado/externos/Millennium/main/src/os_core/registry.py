"""
LG-Math-OS Registry Module

Lightweight registry for managing Millennium Problem frameworks and their
candidate bridges.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Dict, List, Optional

from .framework import Bridge, Framework


class ProblemCategory(Enum):
    """Categories of Millennium Problems."""

    SPECTRAL = "spectral"
    COMPLEXITY = "complexity"
    PDE_ENERGY = "pde_energy"
    GEOMETRIC = "geometric"
    NUMBER_THEORY = "number_theory"


@dataclass
class FrameworkEntry:
    """
    Registry entry for a framework.
    """

    framework: Framework
    category: ProblemCategory
    clay_conjecture: str
    bridges: List[Bridge] = field(default_factory=list)
    is_solved: bool = False
    solver: Optional[str] = None
    year_solved: Optional[int] = None

    @property
    def name(self) -> str:
        return self.framework.name


class FrameworkRegistry:
    """Manage registered frameworks and associated data."""

    def __init__(self) -> None:
        self._entries: Dict[str, FrameworkEntry] = {}

    def __contains__(self, name: str) -> bool:  # pragma: no cover - trivial
        return name in self._entries

    def __len__(self) -> int:  # pragma: no cover - trivial
        return len(self._entries)

    def register(
        self,
        framework: Framework,
        category: ProblemCategory,
        clay_conjecture: str,
        is_solved: bool = False,
        solver: Optional[str] = None,
        year_solved: Optional[int] = None,
    ) -> None:
        """Register a new framework entry."""

        self._entries[framework.name] = FrameworkEntry(
            framework=framework,
            category=category,
            clay_conjecture=clay_conjecture,
            is_solved=is_solved,
            solver=solver,
            year_solved=year_solved,
        )

    def get(self, name: str) -> Optional[FrameworkEntry]:
        """Retrieve a registry entry by name."""

        return self._entries.get(name)

    def list_all(self) -> List[str]:
        """List names of all registered frameworks."""

        return list(self._entries.keys())

    def list_by_category(self, category: ProblemCategory) -> List[str]:
        """List frameworks matching a category."""

        return [
            name for name, entry in self._entries.items() if entry.category == category
        ]

    def list_solved(self) -> List[str]:
        """List solved frameworks."""

        return [name for name, entry in self._entries.items() if entry.is_solved]

    def list_unsolved(self) -> List[str]:
        """List unsolved frameworks."""

        return [name for name, entry in self._entries.items() if not entry.is_solved]

    def add_bridge(self, name: str, bridge: Bridge) -> bool:
        """Attach a bridge to a registered framework."""

        entry = self._entries.get(name)
        if entry is None:
            return False
        entry.bridges.append(bridge)
        return True

    def get_bridges(self, name: str) -> List[Bridge]:
        """Return bridges for a framework, empty if missing."""

        entry = self._entries.get(name)
        return entry.bridges if entry else []

    def unregister(self, name: str) -> bool:
        """Remove a framework from the registry."""

        return self._entries.pop(name, None) is not None

    def get_statistics(self) -> Dict[str, int]:
        """Return simple statistics."""

        solved = len(self.list_solved())
        total = len(self._entries)
        return {"total": total, "solved": solved, "unsolved": total - solved}


__all__ = [
    "ProblemCategory",
    "FrameworkEntry",
    "FrameworkRegistry",
]
