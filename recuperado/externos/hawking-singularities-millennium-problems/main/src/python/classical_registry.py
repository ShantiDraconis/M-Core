"""
Classical Repositories Registry.

This module defines the mapping from Clay problem identifiers to their
corresponding classical repository paths under external/.

Note: These repositories are intended to be added as git submodules.
The user may not have all repositories created yet.
"""

from typing import Dict, Optional
import os


# Mapping from Clay problem identifiers to classical repository paths
CLASSICAL_REPOS: Dict[str, str] = {
    "RH": "external/millennium-riemann-classical",
    "NS": "external/millennium-navier-stokes-classical",
    "PNP": "external/millennium-p-vs-np-classical",
    "BSD": "external/millennium-bsd-classical",
    "Hodge": "external/millennium-hodge-classical",
    "YM": "external/millennium-yang-mills-classical",
    "Foundations": "external/unified-classical-foundations",
}


# Full problem names for display
PROBLEM_NAMES: Dict[str, str] = {
    "RH": "Riemann Hypothesis",
    "NS": "Navier-Stokes Regularity",
    "PNP": "P vs NP",
    "BSD": "Birch and Swinnerton-Dyer Conjecture",
    "Hodge": "Hodge Conjecture",
    "YM": "Yang-Mills Mass Gap",
    "Foundations": "Unified Classical Foundations",
}


# Problem types/categories
PROBLEM_TYPES: Dict[str, str] = {
    "RH": "Number theory",
    "NS": "PDE",
    "PNP": "Complexity",
    "BSD": "Number theory / Algebraic geometry",
    "Hodge": "Algebraic geometry",
    "YM": "Quantum field theory",
    "Foundations": "Foundations",
}


# Main objects implemented in each repo
MAIN_OBJECTS: Dict[str, str] = {
    "RH": "zeta, xi, zeros, functional equation",
    "NS": "3D incompressible NS, energy norms, blow-up criteria",
    "PNP": "complexity classes, SAT, reductions",
    "BSD": "elliptic curves, L-functions, Mordell-Weil",
    "Hodge": "cohomology, cycles, Laplacians",
    "YM": "gauge theory, energy spectrum, mass gap",
    "Foundations": "ZFC, limits, proofs",
}


# Related Hawking functional
HAWKING_FUNCTIONALS: Dict[str, str] = {
    "RH": "H_RH(s, ε) = (ξ(s+ε) - ξ(s-ε)) / (2ε)",
    "NS": "H_NS(t) = sup_x ||∇u(x,t)||",
    "PNP": "H_PNP(n) = log(T_NP(n) / T_P(n))",
    "BSD": "H_BSD(s) = L(E,s) / (s-1)^r",
    "Hodge": "H_Hodge(ε) = ||Δ_ε ω||",
    "YM": "H_YM(λ) = E_λ(A)",
    "Foundations": "Universal Hawking Functional",
}


def get_repo_path(problem_id: str) -> Optional[str]:
    """
    Get the repository path for a Clay problem.
    
    Args:
        problem_id: Problem identifier (RH, NS, PNP, BSD, Hodge, YM, Foundations)
    
    Returns:
        Path to the repository under external/, or None if not found
    """
    return CLASSICAL_REPOS.get(problem_id)


def get_full_path(problem_id: str, base_dir: Optional[str] = None) -> Optional[str]:
    """
    Get the full absolute path to a classical repository.
    
    Args:
        problem_id: Problem identifier
        base_dir: Base directory of the project (default: parent of src/)
    
    Returns:
        Full path to the repository, or None if not found
    """
    repo_path = get_repo_path(problem_id)
    if repo_path is None:
        return None
    
    if base_dir is None:
        # Assume we're in src/python, go up two levels
        base_dir = os.path.dirname(os.path.dirname(os.path.dirname(__file__)))
    
    return os.path.join(base_dir, repo_path)


def repo_exists(problem_id: str, base_dir: Optional[str] = None) -> bool:
    """
    Check if a classical repository exists.
    
    Args:
        problem_id: Problem identifier
        base_dir: Base directory of the project
    
    Returns:
        True if the repository directory exists
    """
    full_path = get_full_path(problem_id, base_dir)
    return full_path is not None and os.path.isdir(full_path)


def list_available_repos(base_dir: Optional[str] = None) -> Dict[str, bool]:
    """
    List all classical repositories and their availability.
    
    Args:
        base_dir: Base directory of the project
    
    Returns:
        Dictionary mapping problem IDs to availability status
    """
    return {pid: repo_exists(pid, base_dir) for pid in CLASSICAL_REPOS}


def get_problem_info(problem_id: str) -> Optional[Dict]:
    """
    Get full information about a problem.
    
    Args:
        problem_id: Problem identifier
    
    Returns:
        Dictionary with all problem information, or None if not found
    """
    if problem_id not in CLASSICAL_REPOS:
        return None
    
    return {
        'id': problem_id,
        'name': PROBLEM_NAMES.get(problem_id, problem_id),
        'type': PROBLEM_TYPES.get(problem_id, 'Unknown'),
        'objects': MAIN_OBJECTS.get(problem_id, ''),
        'hawking_functional': HAWKING_FUNCTIONALS.get(problem_id, ''),
        'repo_path': CLASSICAL_REPOS[problem_id],
    }


def print_registry():
    """Print the full registry in a formatted table."""
    print("=" * 80)
    print("Classical Repositories Registry")
    print("=" * 80)
    print()
    print(f"{'ID':<12} {'Name':<30} {'Type':<20}")
    print("-" * 80)
    
    for pid in CLASSICAL_REPOS:
        name = PROBLEM_NAMES.get(pid, pid)
        ptype = PROBLEM_TYPES.get(pid, 'Unknown')
        print(f"{pid:<12} {name:<30} {ptype:<20}")
    
    print()
    print("Repository paths (under external/):")
    for pid, path in CLASSICAL_REPOS.items():
        print(f"  {pid}: {path}")
    print()


if __name__ == "__main__":
    print_registry()
