"""
Registry Module

Maps each Millennium Problem to its corresponding modules:
- Python computational module
- Formal proof modules (Lean 4, Coq, Isabelle, Agda)
"""

from typing import Dict, List, Optional

class ProblemRegistry:
    """Registry for Millennium Prize Problems"""
    
    def __init__(self):
        self.problems = {
            'riemann': {
                'name': 'Riemann Hypothesis',
                'python_module': 'python.zeta_zeros',
                'lean_module': 'lean4.Millennium.Delta.RiemannModule',
                'coq_module': 'coq.millennium.RiemannModule',
                'isabelle_module': 'isabelle.Millennium.RiemannModule',
                'agda_module': None,  # Combined in MillenniumTheorem
                'config': 'Millennium/problems/riemann/scenario_config.yaml',
            },
            'navier_stokes': {
                'name': 'Navier-Stokes Existence and Smoothness',
                'python_module': None,  # TODO: Create NS module
                'lean_module': 'lean4.Millennium.Delta.NavierStokesModule',
                'coq_module': 'coq.millennium.NavierStokesModule',
                'isabelle_module': 'isabelle.Millennium.NavierStokesModule',
                'agda_module': None,
                'config': 'Millennium/problems/navier_stokes/scenario_config.yaml',
            },
            'p_vs_np': {
                'name': 'P vs NP',
                'python_module': None,  # TODO: Create PvsNP module
                'lean_module': 'lean4.Millennium.Delta.PvsNPModule',
                'coq_module': 'coq.millennium.PvsNPModule',
                'isabelle_module': 'isabelle.Millennium.PvsNPModule',
                'agda_module': None,
                'config': 'Millennium/problems/p_vs_np/scenario_config.yaml',
            },
            'bsd': {
                'name': 'Birch and Swinnerton-Dyer Conjecture',
                'python_module': None,  # TODO: Create BSD module
                'lean_module': 'lean4.Millennium.Delta.BSDModule',
                'coq_module': 'coq.millennium.BSDModule',
                'isabelle_module': 'isabelle.Millennium.BSDModule',
                'agda_module': None,
                'config': 'Millennium/problems/bsd/scenario_config.yaml',
            },
            'yang_mills': {
                'name': 'Yang-Mills Mass Gap',
                'python_module': None,  # TODO: Create YM module
                'lean_module': 'lean4.Millennium.Delta.YangMillsModule',
                'coq_module': 'coq.millennium.YangMillsModule',
                'isabelle_module': 'isabelle.Millennium.YangMillsModule',
                'agda_module': None,
                'config': 'Millennium/problems/yang_mills/scenario_config.yaml',
            },
            'hodge': {
                'name': 'Hodge Conjecture',
                'python_module': None,  # TODO: Create Hodge module
                'lean_module': 'lean4.Millennium.Delta.HodgeModule',
                'coq_module': 'coq.millennium.HodgeModule',
                'isabelle_module': 'isabelle.Millennium.HodgeModule',
                'agda_module': None,
                'config': 'Millennium/problems/hodge/scenario_config.yaml',
            },
            'poincare': {
                'name': 'Poincaré Conjecture',
                'python_module': None,  # TODO: Create Poincaré module
                'lean_module': 'lean4.Millennium.Delta.PoincareModule',
                'coq_module': 'coq.millennium.PoincareModule',
                'isabelle_module': 'isabelle.Millennium.PoincareModule',
                'agda_module': None,
                'config': 'Millennium/problems/poincare/scenario_config.yaml',
            },
        }
    
    def get_problem(self, key: str) -> Optional[Dict]:
        """Get problem information by key"""
        return self.problems.get(key)
    
    def list_problems(self) -> List[str]:
        """List all problem keys"""
        return list(self.problems.keys())
    
    def get_python_module(self, key: str) -> Optional[str]:
        """Get Python module path for a problem"""
        problem = self.get_problem(key)
        return problem['python_module'] if problem else None
    
    def get_formal_modules(self, key: str) -> Dict[str, Optional[str]]:
        """Get all formal proof module paths for a problem"""
        problem = self.get_problem(key)
        if not problem:
            return {}
        return {
            'lean': problem['lean_module'],
            'coq': problem['coq_module'],
            'isabelle': problem['isabelle_module'],
            'agda': problem['agda_module'],
        }


# Global registry instance
registry = ProblemRegistry()
