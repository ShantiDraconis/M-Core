"""Registry for problem structures and metadata."""

from typing import Dict, List, Optional, Any
from .framework import ProblemStructure


class ProblemRegistry:
    """
    Registry for Millennium Problems and their structures.
    """
    
    # Problem identifiers
    RH = "RH"
    PVSNP = "PvsNP"
    NS = "NS"
    BSD = "BSD"
    HODGE = "Hodge"
    YM = "YM"
    POINCARE = "Poincare"
    
    ALL_PROBLEMS = [RH, PVSNP, NS, BSD, HODGE, YM, POINCARE]
    
    # Problem groups
    SPECTRAL = [RH, BSD]
    PDE = [NS, YM]
    COMPLEXITY = [PVSNP]
    GEOMETRIC = [HODGE, POINCARE]
    
    SOLVED = [POINCARE]
    OPEN = [RH, PVSNP, NS, BSD, HODGE, YM]
    
    def __init__(self):
        self._structures: Dict[str, ProblemStructure] = {}
        self._metadata: Dict[str, Dict[str, Any]] = {}
    
    def register_structure(
        self,
        name: str,
        structure: ProblemStructure,
        metadata: Optional[Dict[str, Any]] = None
    ) -> None:
        """Register a problem structure."""
        self._structures[name] = structure
        if metadata:
            self._metadata[name] = metadata
    
    def get_structure(self, name: str) -> Optional[ProblemStructure]:
        """Get a registered structure."""
        return self._structures.get(name)
    
    def get_metadata(self, name: str) -> Optional[Dict[str, Any]]:
        """Get problem metadata."""
        return self._metadata.get(name)
    
    def list_registered(self) -> List[str]:
        """List all registered problems."""
        return list(self._structures.keys())
    
    @classmethod
    def get_group(cls, group: str) -> List[str]:
        """Get problems in a named group."""
        groups = {
            "spectral": cls.SPECTRAL,
            "pde": cls.PDE,
            "complexity": cls.COMPLEXITY,
            "geometric": cls.GEOMETRIC,
            "solved": cls.SOLVED,
            "open": cls.OPEN,
        }
        return groups.get(group.lower(), [])
    
    @classmethod
    def get_domain(cls, problem: str) -> Optional[str]:
        """Get the domain classification for a problem."""
        if problem in cls.SPECTRAL:
            return "spectral"
        if problem in cls.PDE:
            return "pde"
        if problem in cls.COMPLEXITY:
            return "complexity"
        if problem in cls.GEOMETRIC:
            return "geometric"
        return None


# Default registry instance
registry = ProblemRegistry()
