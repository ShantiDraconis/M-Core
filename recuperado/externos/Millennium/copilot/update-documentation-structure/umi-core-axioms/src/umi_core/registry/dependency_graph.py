from dataclasses import dataclass, field
from typing import Dict, List


@dataclass
class DependencyGraph:
    """Grafo simples de dependência entre teoremas."""

    edges: Dict[str, List[str]] = field(default_factory=dict)

    def add_dependency(self, theorem: str, depends_on: str) -> None:
        self.edges.setdefault(theorem, []).append(depends_on)

    def get_dependencies(self, theorem: str) -> List[str]:
        return self.edges.get(theorem, [])

    def is_acyclic(self) -> bool:
        visited = set()
        stack = set()

        def visit(node: str) -> bool:
            if node in stack:
                return False
            if node in visited:
                return True
            stack.add(node)
            for dep in self.edges.get(node, []):
                if not visit(dep):
                    return False
            stack.remove(node)
            visited.add(node)
            return True

        return all(visit(node) for node in self.edges)
