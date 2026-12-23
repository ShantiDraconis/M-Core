"""Registry for problems and invariants."""

from typing import Any, Callable, Optional


class ProblemRegistry:
    """Registry for millennium problems and their invariants."""

    def __init__(self):
        self._problems: dict[str, dict[str, Any]] = {}

    def register(
        self,
        name: str,
        invariant_fn: Callable,
        description: str = "",
        metadata: Optional[dict] = None,
    ):
        """Register a problem with its invariant computation function.

        Args:
            name: Problem identifier (e.g., 'rh', 'ns', 'ym')
            invariant_fn: Function to compute the invariant
            description: Human-readable description
            metadata: Additional metadata
        """
        self._problems[name] = {
            "invariant_fn": invariant_fn,
            "description": description,
            "metadata": metadata or {},
        }

    def get(self, name: str) -> Optional[dict]:
        """Get problem information by name."""
        return self._problems.get(name)

    def list_problems(self) -> list[str]:
        """List all registered problems."""
        return list(self._problems.keys())

    def compute_invariant(self, name: str, *args, **kwargs) -> Any:
        """Compute invariant for a registered problem.

        Args:
            name: Problem identifier
            *args, **kwargs: Arguments to pass to invariant function

        Returns:
            Computed invariant value
        """
        problem = self.get(name)
        if problem is None:
            raise ValueError(f"Problem '{name}' not registered")
        return problem["invariant_fn"](*args, **kwargs)


# Global registry instance
registry = ProblemRegistry()
