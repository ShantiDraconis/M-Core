"""Registry for managing problems and their components."""

from typing import Any


class ProblemRegistry:
    """Global registry for Clay Millennium Problems and their implementations."""

    def __init__(self):
        """Initialize empty registry."""
        self._problems: dict[str, Any] = {}
        self._invariants: dict[str, Any] = {}
        self._spaces: dict[str, Any] = {}

    def register_problem(self, name: str, problem_class: Any, metadata: dict | None = None) -> None:
        """Register a problem implementation.

        Args:
            name: Problem identifier (e.g., 'riemann_hypothesis')
            problem_class: Problem class
            metadata: Optional metadata dictionary
        """
        self._problems[name] = {"class": problem_class, "metadata": metadata or {}}

    def register_invariant(self, problem: str, name: str, invariant: Any) -> None:
        """Register an invariant for a problem.

        Args:
            problem: Problem identifier
            name: Invariant name
            invariant: Invariant instance
        """
        key = f"{problem}.{name}"
        self._invariants[key] = invariant

    def get_problem(self, name: str) -> Any | None:
        """Retrieve problem implementation.

        Args:
            name: Problem identifier

        Returns:
            Problem class or None
        """
        return self._problems.get(name, {}).get("class")

    def list_problems(self) -> list[str]:
        """List all registered problems.

        Returns:
            List of problem names
        """
        return list(self._problems.keys())


# Global registry instance
registry = ProblemRegistry()
