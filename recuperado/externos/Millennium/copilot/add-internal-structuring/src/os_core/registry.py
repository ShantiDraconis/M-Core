"""
LG-Math-OS Core: Registry Module

This module provides a centralized registry for all components of the
Local-Global Mathematical Operating System, including:
    - Framework instances
    - Bridge candidates
    - Formal specifications
    - Theorems and lemmas
"""

from typing import Dict, List, Optional, Any
from dataclasses import dataclass, field
from enum import Enum


class ComponentType(Enum):
    """Types of components that can be registered."""
    FRAMEWORK = "framework"
    BRIDGE = "bridge"
    THEOREM = "theorem"
    LEMMA = "lemma"
    DEFINITION = "definition"
    CONJECTURE = "conjecture"
    FORMAL_SPEC = "formal_spec"
    EXPERIMENT = "experiment"
    DATASET = "dataset"


class MillenniumProblem(Enum):
    """The seven Millennium Prize Problems."""
    RIEMANN_HYPOTHESIS = "RH"
    P_VS_NP = "PvsNP"
    NAVIER_STOKES = "NS"
    HODGE_CONJECTURE = "Hodge"
    BIRCH_SWINNERTON_DYER = "BSD"
    YANG_MILLS = "YM"
    POINCARE = "Poincare"  # Solved by Perelman


class VerificationStatus(Enum):
    """Verification status of a component."""
    UNVERIFIED = "unverified"
    PARTIALLY_VERIFIED = "partially_verified"
    FORMALLY_VERIFIED = "formally_verified"
    PEER_REVIEWED = "peer_reviewed"


@dataclass
class RegistryEntry:
    """An entry in the component registry."""
    name: str
    component_type: ComponentType
    problem: Optional[MillenniumProblem]
    description: str
    content: Any
    dependencies: List[str] = field(default_factory=list)
    status: VerificationStatus = VerificationStatus.UNVERIFIED
    formal_reference: Optional[str] = None  # Path to Lean/Coq file
    latex_reference: Optional[str] = None   # Path to LaTeX file
    metadata: Dict[str, Any] = field(default_factory=dict)


class Registry:
    """
    Central registry for all LG-Math-OS components.
    
    Provides unified access to frameworks, bridges, theorems, and
    other mathematical objects across all Millennium Problems.
    """
    
    def __init__(self):
        self._entries: Dict[str, RegistryEntry] = {}
        self._by_type: Dict[ComponentType, List[str]] = {t: [] for t in ComponentType}
        self._by_problem: Dict[MillenniumProblem, List[str]] = {p: [] for p in MillenniumProblem}
    
    def register(self, entry: RegistryEntry) -> None:
        """Register a new component."""
        if entry.name in self._entries:
            raise ValueError(f"Component '{entry.name}' already registered")
        
        self._entries[entry.name] = entry
        self._by_type[entry.component_type].append(entry.name)
        if entry.problem:
            self._by_problem[entry.problem].append(entry.name)
    
    def get(self, name: str) -> Optional[RegistryEntry]:
        """Retrieve a component by name."""
        return self._entries.get(name)
    
    def get_by_type(self, component_type: ComponentType) -> List[RegistryEntry]:
        """Get all components of a specific type."""
        return [self._entries[n] for n in self._by_type.get(component_type, [])]
    
    def get_by_problem(self, problem: MillenniumProblem) -> List[RegistryEntry]:
        """Get all components for a specific problem."""
        return [self._entries[n] for n in self._by_problem.get(problem, [])]
    
    def list_all(self) -> List[str]:
        """List all registered component names."""
        return list(self._entries.keys())
    
    def get_dependencies(self, name: str) -> List[RegistryEntry]:
        """Get all dependencies of a component."""
        entry = self._entries.get(name)
        if not entry:
            return []
        return [self._entries[d] for d in entry.dependencies if d in self._entries]
    
    def get_dependents(self, name: str) -> List[RegistryEntry]:
        """Get all components that depend on the given component."""
        return [e for e in self._entries.values() if name in e.dependencies]
    
    def validate_dependencies(self) -> List[str]:
        """Check for missing dependencies. Returns list of errors."""
        errors = []
        for name, entry in self._entries.items():
            for dep in entry.dependencies:
                if dep not in self._entries:
                    errors.append(f"{name} depends on missing component: {dep}")
        return errors
    
    def export_graph(self) -> Dict[str, List[str]]:
        """Export dependency graph as adjacency list."""
        return {name: entry.dependencies for name, entry in self._entries.items()}


# Global registry instance
GLOBAL_REGISTRY = Registry()


def register_component(
    name: str,
    component_type: ComponentType,
    content: Any,
    problem: Optional[MillenniumProblem] = None,
    description: str = "",
    dependencies: List[str] = None,
    **kwargs
) -> None:
    """Convenience function to register a component."""
    entry = RegistryEntry(
        name=name,
        component_type=component_type,
        problem=problem,
        description=description,
        content=content,
        dependencies=dependencies or [],
        **kwargs
    )
    GLOBAL_REGISTRY.register(entry)
