from typing import Dict, Iterable, List, Set

from .theorem_registry import Theorem


class DependencyGraph:
    def __init__(self, theorems: Iterable[Theorem]):
        self._graph: Dict[str, Set[str]] = {
            th.identifier: set(th.depends_on) for th in theorems
        }

    def is_acyclic(self) -> bool:
        visited: Set[str] = set()
        stack: Set[str] = set()

        def dfs(node: str) -> bool:
            if node in stack:
                return False
            if node in visited:
                return True
            visited.add(node)
            stack.add(node)
            for dep in self._graph.get(node, set()):
                if dep not in self._graph:
                    raise KeyError(f"Unknown dependency {dep} referenced by {node}")
                if not dfs(dep):
                    return False
            stack.remove(node)
            return True

        return all(dfs(node) for node in self._graph)

    def topological_order(self) -> List[str]:
        resolved: List[str] = []
        temporary: Set[str] = set()
        permanent: Set[str] = set()

        def visit(node: str) -> None:
            if node in permanent:
                return
            if node in temporary:
                raise ValueError("Cycle detected during ordering.")
            temporary.add(node)
            for dep in self._graph.get(node, set()):
                if dep not in self._graph:
                    raise KeyError(f"Unknown dependency {dep} referenced by {node}")
                visit(dep)
            permanent.add(node)
            temporary.remove(node)
            resolved.append(node)

        for node in self._graph:
            visit(node)
        return resolved
