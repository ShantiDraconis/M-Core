"""Registro de teoremas e dependências."""

from .theorem_registry import Theorem, THEOREMS, get_theorem
from .dependency_graph import DependencyGraph

__all__ = ["Theorem", "THEOREMS", "get_theorem", "DependencyGraph"]
