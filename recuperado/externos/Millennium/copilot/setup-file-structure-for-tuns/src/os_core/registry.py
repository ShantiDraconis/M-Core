"""
LG-Math-OS Registry Module

This module provides a registry for managing and accessing all Millennium Problem
frameworks within the LG-Math-OS system.

The registry allows:
- Registration of problem frameworks
- Lookup by problem name
- Enumeration of all registered problems
- Status tracking across all problems
"""

from typing import Dict, List, Optional, Type
from .framework import Framework, MillenniumProblem, FrameworkStatus
Registry Module - Framework registration and management

This module provides a central registry for all Millennium Problem frameworks.
It acts as the "kernel" that manages the different problem "drivers".

Features:
- Register and retrieve frameworks by name
- Query frameworks by properties
- Manage framework lifecycle
"""

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Any, Callable
from enum import Enum
import threading

from .framework import Framework, Bridge


class ProblemCategory(Enum):
    """Categories of Millennium Problems."""
    SPECTRAL = "spectral"           # RH, BSD - L-function related
    COMPLEXITY = "complexity"       # P vs NP
    PDE_ENERGY = "pde_energy"      # Navier-Stokes, Yang-Mills
    GEOMETRIC = "geometric"         # Hodge, Poincaré
    NUMBER_THEORY = "number_theory" # RH, BSD


@dataclass
class FrameworkEntry:
    """
    An entry in the framework registry.
    
    Attributes:
        framework: The registered Framework
        category: The problem category
        clay_conjecture: The Clay Institute conjecture statement
        bridges: List of known bridge candidates
        is_solved: Whether the problem is solved (e.g., Poincaré)
        solver: Who solved it, if solved
        year_solved: Year solved, if applicable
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
    """
    Central registry for Millennium Problem frameworks.
    
    This singleton-like class maintains a collection of all registered
    frameworks and provides methods to access and query them.
    """
    
    _instance: Optional['FrameworkRegistry'] = None
    
    def __new__(cls) -> 'FrameworkRegistry':
        if cls._instance is None:
            cls._instance = super().__new__(cls)
            cls._instance._frameworks: Dict[str, Framework] = {}
            cls._instance._problems: Dict[str, Type[MillenniumProblem]] = {}
        return cls._instance
    
    def register_framework(self, framework: Framework) -> None:
        """
        Register a framework in the registry.
        
        Args:
            framework: The Framework instance to register
        """
        self._frameworks[framework.name] = framework
    
    def register_problem(self, name: str, problem_class: Type[MillenniumProblem]) -> None:
        """
        Register a Millennium Problem class.
        
        Args:
            name: Short identifier for the problem (e.g., "RH", "NS")
            problem_class: The MillenniumProblem subclass
        """
        self._problems[name] = problem_class
        # Also register its framework
        instance = problem_class()
        self.register_framework(instance.create_framework())
    
    def get_framework(self, name: str) -> Optional[Framework]:
        """
        Retrieve a framework by name.
        
        Args:
            name: The name of the framework
            
        Returns:
            The Framework if found, None otherwise
        """
        return self._frameworks.get(name)
    
    def get_problem(self, name: str) -> Optional[Type[MillenniumProblem]]:
        """
        Retrieve a problem class by name.
        
        Args:
            name: The short identifier of the problem
            
        Returns:
            The MillenniumProblem subclass if found, None otherwise
        """
        return self._problems.get(name)
    
    def list_frameworks(self) -> List[str]:
        """Return list of all registered framework names."""
        return list(self._frameworks.keys())
    
    def list_problems(self) -> List[str]:
        """Return list of all registered problem identifiers."""
        return list(self._problems.keys())
    
    def get_status_summary(self) -> Dict[str, FrameworkStatus]:
        """
        Get status summary of all registered frameworks.
        
        Returns:
            Dictionary mapping framework names to their status
        """
        return {name: fw.status for name, fw in self._frameworks.items()}
    
    def get_solved_problems(self) -> List[str]:
        """Return list of solved problems (complete bridge)."""
        return [
            name for name, fw in self._frameworks.items()
            if fw.status == FrameworkStatus.COMPLETE
        ]
    
    def get_unsolved_problems(self) -> List[str]:
        """Return list of unsolved problems."""
        return [
            name for name, fw in self._frameworks.items()
            if fw.status != FrameworkStatus.COMPLETE
        ]
    
    def clear(self) -> None:
        """Clear all registered frameworks and problems."""
        self._frameworks.clear()
        self._problems.clear()


# Global registry instance
registry = FrameworkRegistry()


def get_registry() -> FrameworkRegistry:
    """Get the global framework registry."""
    return registry


# Problem identifiers for the 7 Millennium Problems
MILLENNIUM_PROBLEMS = [
    "RH",        # Riemann Hypothesis
    "NS",        # Navier-Stokes
    "Hodge",     # Hodge Conjecture
    "BSD",       # Birch and Swinnerton-Dyer
    "YM",        # Yang-Mills
    "PNP",       # P vs NP
    "Poincare",  # Poincaré Conjecture (SOLVED)
]


if __name__ == "__main__":
    # Demonstration of registry
    print("LG-Math-OS Framework Registry")
    print("=" * 40)
    print(f"Millennium Problems: {MILLENNIUM_PROBLEMS}")
    print(f"Registered frameworks: {registry.list_frameworks()}")
    This is the main "service registry" of the Local-Global OS.
    It manages all registered frameworks and provides query capabilities.
    
    Usage:
        registry = FrameworkRegistry()
        registry.register(framework_rh, category=ProblemCategory.SPECTRAL, ...)
        rh = registry.get("riemann_hypothesis")
    """
    
    _instance: Optional["FrameworkRegistry"] = None
    _lock = threading.Lock()
    
    def __init__(self):
        self._frameworks: Dict[str, FrameworkEntry] = {}
        self._bridges: Dict[str, List[Bridge]] = {}
    
    @classmethod
    def get_instance(cls) -> "FrameworkRegistry":
        """Get the singleton instance of the registry."""
        if cls._instance is None:
            with cls._lock:
                if cls._instance is None:
                    cls._instance = cls()
        return cls._instance
    
    def register(
        self,
        framework: Framework,
        category: ProblemCategory,
        clay_conjecture: str,
        is_solved: bool = False,
        solver: Optional[str] = None,
        year_solved: Optional[int] = None
    ) -> None:
        """
        Register a new framework.
        
        Args:
            framework: The Framework to register
            category: The problem category
            clay_conjecture: The official Clay conjecture statement
            is_solved: Whether the problem is solved
            solver: Who solved it, if solved
            year_solved: Year solved, if applicable
        """
        entry = FrameworkEntry(
            framework=framework,
            category=category,
            clay_conjecture=clay_conjecture,
            is_solved=is_solved,
            solver=solver,
            year_solved=year_solved
        )
        self._frameworks[framework.name] = entry
    
    def get(self, name: str) -> Optional[FrameworkEntry]:
        """Get a framework by name."""
        return self._frameworks.get(name)
    
    def get_framework(self, name: str) -> Optional[Framework]:
        """Get just the Framework object by name."""
        entry = self.get(name)
        return entry.framework if entry else None
    
    def list_all(self) -> List[str]:
        """List all registered framework names."""
        return list(self._frameworks.keys())
    
    def list_by_category(self, category: ProblemCategory) -> List[str]:
        """List frameworks in a given category."""
        return [
            name for name, entry in self._frameworks.items()
            if entry.category == category
        ]
    
    def list_unsolved(self) -> List[str]:
        """List unsolved problem frameworks."""
        return [
            name for name, entry in self._frameworks.items()
            if not entry.is_solved
        ]
    
    def list_solved(self) -> List[str]:
        """List solved problem frameworks."""
        return [
            name for name, entry in self._frameworks.items()
            if entry.is_solved
        ]
    
    def add_bridge(self, framework_name: str, bridge: Bridge) -> bool:
        """
        Add a bridge candidate to a framework.
        
        Returns:
            True if successful, False if framework not found.
        """
        entry = self.get(framework_name)
        if entry is None:
            return False
        entry.bridges.append(bridge)
        return True
    
    def get_bridges(self, framework_name: str) -> List[Bridge]:
        """Get all bridge candidates for a framework."""
        entry = self.get(framework_name)
        return entry.bridges if entry else []
    
    def unregister(self, name: str) -> bool:
        """
        Unregister a framework.
        
        Returns:
            True if successful, False if not found.
        """
        if name in self._frameworks:
            del self._frameworks[name]
            return True
        return False
    
    def clear(self) -> None:
        """Clear all registered frameworks."""
        self._frameworks.clear()
    
    def get_statistics(self) -> Dict[str, Any]:
        """Get statistics about registered frameworks."""
        total = len(self._frameworks)
        solved = len(self.list_solved())
        unsolved = len(self.list_unsolved())
        
        categories = {}
        for category in ProblemCategory:
            categories[category.value] = len(self.list_by_category(category))
        
        return {
            "total": total,
            "solved": solved,
            "unsolved": unsolved,
            "by_category": categories
        }
    
    def __len__(self) -> int:
        return len(self._frameworks)
    
    def __contains__(self, name: str) -> bool:
        return name in self._frameworks
    
    def __iter__(self):
        return iter(self._frameworks.values())


# Global registry instance getter
def get_registry() -> FrameworkRegistry:
    """Get the global framework registry instance."""
    return FrameworkRegistry.get_instance()


# Problem identifiers
PROBLEM_RH = "riemann_hypothesis"
PROBLEM_NS = "navier_stokes"
PROBLEM_HODGE = "hodge_conjecture"
PROBLEM_BSD = "birch_swinnerton_dyer"
PROBLEM_YM = "yang_mills"
PROBLEM_PNP = "p_vs_np"
PROBLEM_POINCARE = "poincare"

ALL_MILLENNIUM_PROBLEMS = [
    PROBLEM_RH,
    PROBLEM_NS,
    PROBLEM_HODGE,
    PROBLEM_BSD,
    PROBLEM_YM,
    PROBLEM_PNP,
    PROBLEM_POINCARE
]
