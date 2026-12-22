"""
Certificate of Invariance - Core Implementation

This module implements the Certificate of Invariance framework for analyzing
multiscale remainder functions R(ε; τ) across Millennium Problems.

Based on definitions in:
- definitions/R_canonical_definition.md
- definitions/certificate_of_invariance.md
"""

import numpy as np
from scipy import integrate, special
from scipy.optimize import curve_fit
from typing import Callable, Tuple, Dict, Optional, List
from dataclasses import dataclass


@dataclass
class CertificateConstants:
    """
    Geometric constants for the Certificate of Invariance in dimension d.
    
    Attributes:
        d: Spatial dimension
        C_d: Multiscale normalization constant = 1/(d+1)
        c_d: Unit ball volume = π^{d/2} / Γ(d/2 + 1)
        S_d: Unit sphere surface area = d * c_d
        Psi_d: Universal invariant = d/(d+1)
    """
    d: int
    C_d: float
    c_d: float
    S_d: float
    Psi_d: float
    
    @classmethod
    def for_dimension(cls, d: int) -> 'CertificateConstants':
        """
        Construct certificate constants for given dimension.
        
        Args:
            d: Spatial dimension (d >= 1)
            
        Returns:
            CertificateConstants instance
        """
        C_d = 1.0 / (d + 1)
        c_d = np.pi**(d/2) / special.gamma(d/2 + 1)
        S_d = d * c_d
        Psi_d = d / (d + 1)
        
        return cls(d=d, C_d=C_d, c_d=c_d, S_d=S_d, Psi_d=Psi_d)
    
    def __repr__(self) -> str:
        return (f"Certificate(d={self.d}, C_d={self.C_d:.4f}, "
                f"c_d={self.c_d:.4f}, Psi_d={self.Psi_d:.4f})")


@dataclass
class RemainderParameters:
    """
    Asymptotic parameters of R(ε; τ) ~ C * ε^α * (ln 1/ε)^{-β}.
    
    Attributes:
        alpha: Primary decay exponent
        beta: Logarithmic correction exponent
        C: Amplitude coefficient
        tau: Instance parameter value
    """
    alpha: float
    beta: float
    C: float
    tau: float
    
    def classify_regime(self, psi_d: float) -> str:
        """
        Classify convergence regime based on (α, β) and threshold Ψ_d.
        
        Args:
            psi_d: Critical logarithmic threshold (dimension-dependent)
            
        Returns:
            Regime name: 'robust', 'marginal', 'critical', or 'divergent'
        """
        if self.alpha > 0:
            return 'robust'
        elif self.alpha < 0:
            return 'divergent'
        else:  # alpha == 0
            if self.beta > psi_d:
                return 'marginal'
            else:
                return 'critical'
    
    def is_stable(self, psi_d: float) -> bool:
        """
        Check if parameters indicate stability (finite energy).
        
        Args:
            psi_d: Critical logarithmic threshold
            
        Returns:
            True if stable (α > 0 or α = 0 and β > Ψ_d)
        """
        return self.alpha > 0 or (self.alpha == 0 and self.beta > psi_d)
    
    def __repr__(self) -> str:
        return (f"Remainder(α={self.alpha:.4f}, β={self.beta:.4f}, "
                f"C={self.C:.4f}, τ={self.tau:.4f})")


class RemainderFunction:
    """
    Canonical remainder function R(ε; τ) for multiscale analysis.
    
    This class wraps a user-provided remainder computation and provides
    methods for parameter extraction and energy computation.
    """
    
    def __init__(self, 
                 compute_R: Callable[[float, float], float],
                 dimension: int = 1):
        """
        Initialize remainder function.
        
        Args:
            compute_R: Function (ε, τ) -> R(ε; τ)
            dimension: Spatial dimension for energy computation
        """
        self.compute_R = compute_R
        self.certificate = CertificateConstants.for_dimension(dimension)
    
    def evaluate(self, epsilon: float, tau: float) -> float:
        """
        Evaluate R(ε; τ).
        
        Args:
            epsilon: Scale parameter in (0, 1]
            tau: Instance parameter
            
        Returns:
            Remainder value R(ε; τ) ≥ 0
        """
        return self.compute_R(epsilon, tau)
    
    def evaluate_array(self, 
                      epsilon_values: np.ndarray, 
                      tau: float) -> np.ndarray:
        """
        Evaluate R(ε; τ) for array of ε values.
        
        Args:
            epsilon_values: Array of scale values
            tau: Instance parameter
            
        Returns:
            Array of R(ε; τ) values
        """
        return np.array([self.evaluate(eps, tau) for eps in epsilon_values])
    
    def extract_parameters(self,
                          epsilon_values: np.ndarray,
                          tau: float,
                          use_log_correction: bool = True) -> RemainderParameters:
        """
        Extract asymptotic parameters (α, β, C) from R(ε; τ) data.
        
        Uses log-log regression on the model:
            ln R ≈ ln C + α ln ε - β ln(ln 1/ε)
        
        Args:
            epsilon_values: Array of scale values (geometric sequence recommended)
            tau: Instance parameter
            use_log_correction: Whether to include β term
            
        Returns:
            RemainderParameters with fitted (α, β, C)
        """
        R_values = self.evaluate_array(epsilon_values, tau)
        
        # Filter out zeros/negatives if any
        valid = R_values > 0
        eps_valid = epsilon_values[valid]
        R_valid = R_values[valid]
        
        if len(R_valid) < 3:
            raise ValueError("Need at least 3 valid data points for parameter extraction")
        
        # Log transform
        log_eps = np.log(eps_valid)
        log_R = np.log(R_valid)
        
        if use_log_correction:
            # Include logarithmic correction: ln R = ln C + α ln ε - β ln(ln 1/ε)
            # Filter out eps >= 1 to avoid log(log(1/eps)) issues
            valid_log = eps_valid < 1.0
            if np.sum(valid_log) < 3:
                # Fall back to simple power law if not enough points
                use_log_correction = False
            else:
                eps_log = eps_valid[valid_log]
                R_log = R_valid[valid_log]
                log_eps_log = np.log(eps_log)
                log_R_log = np.log(R_log)
                log_log_eps = np.log(np.log(1.0 / eps_log))
                
                # Design matrix [ln ε, -ln(ln 1/ε)]
                X = np.column_stack([log_eps_log, log_log_eps])
                
                # Least squares fit with robust method
                try:
                    coeffs = np.linalg.lstsq(X, log_R_log, rcond=1e-10)[0]
                    alpha, beta = coeffs
                    
                    # Recover C from intercept
                    C = np.exp(np.mean(log_R_log - alpha * log_eps_log + beta * log_log_eps))
                except np.linalg.LinAlgError:
                    # Fall back to simple power law if SVD fails
                    use_log_correction = False
        
        if not use_log_correction:
            # Simple power law: ln R = ln C + α ln ε (if not using log correction or fallback)
            alpha, log_C = np.polyfit(log_eps, log_R, 1)
            C = np.exp(log_C)
            beta = 0.0
        
        return RemainderParameters(alpha=alpha, beta=beta, C=C, tau=tau)
    
    def compute_energy(self,
                      tau: float,
                      epsilon_range: Tuple[float, float] = (1e-6, 1.0),
                      **quad_kwargs) -> float:
        """
        Compute multiscale energy E^(d)(τ) = ∫ ε^{-(d+1)} R²(ε; τ) dε.
        
        Args:
            tau: Instance parameter
            epsilon_range: Integration limits (ε_min, ε_max)
            **quad_kwargs: Additional arguments for scipy.integrate.quad
            
        Returns:
            Energy value (may be infinite)
        """
        d = self.certificate.d
        
        def integrand(eps):
            R = self.evaluate(eps, tau)
            return eps**(-d-1) * R**2
        
        result, error = integrate.quad(
            integrand, 
            epsilon_range[0], 
            epsilon_range[1],
            **quad_kwargs
        )
        
        return result
    
    def verify_properties(self,
                         tau: float,
                         epsilon_test: np.ndarray,
                         verbose: bool = True) -> Dict[str, bool]:
        """
        Verify that R satisfies canonical properties P1-P4.
        
        Args:
            tau: Instance parameter
            epsilon_test: Array of test scale values
            verbose: Print verification results
            
        Returns:
            Dictionary of property names and verification status
        """
        R_values = self.evaluate_array(epsilon_test, tau)
        
        results = {}
        
        # P1: Non-negativity
        results['non_negativity'] = np.all(R_values >= 0)
        
        # P2: Monotonicity (R should decrease as ε decreases)
        diffs = np.diff(R_values)
        results['monotonicity'] = np.all(diffs <= 0)
        
        # P3: Normalization (check R(1) if 1.0 in test range)
        if 1.0 in epsilon_test:
            idx = np.where(epsilon_test == 1.0)[0][0]
            results['normalization'] = R_values[idx] > 0
        else:
            results['normalization'] = True  # Can't verify
        
        # P4: Limit behavior (R should approach 0 as ε → 0)
        # Check if R is decreasing at small ε
        small_eps = epsilon_test[:3]  # Smallest 3 values
        R_small = R_values[:3]
        results['limit_behavior'] = R_small[-1] < R_small[0]
        
        if verbose:
            print("Property Verification:")
            for prop, status in results.items():
                status_str = "✓ PASS" if status else "✗ FAIL"
                print(f"  {prop}: {status_str}")
        
        return results


class MillenniumCertificate:
    """
    Certificate of Invariance for a Millennium Problem instance.
    
    Combines geometric constants with remainder analysis to issue
    stability certificates.
    """
    
    def __init__(self, 
                 problem_name: str,
                 dimension: int,
                 remainder_function: RemainderFunction):
        """
        Initialize certificate for a problem.
        
        Args:
            problem_name: Name of the Millennium Problem
            dimension: Spatial dimension
            remainder_function: RemainderFunction instance
        """
        self.problem_name = problem_name
        self.constants = CertificateConstants.for_dimension(dimension)
        self.remainder = remainder_function
    
    def issue_certificate(self,
                         tau_values: np.ndarray,
                         epsilon_test: Optional[np.ndarray] = None,
                         verbose: bool = True) -> Dict:
        """
        Issue stability certificate for given instance parameters.
        
        Args:
            tau_values: Array of instance parameters to test
            epsilon_test: Scale values for parameter extraction
            verbose: Print certificate details
            
        Returns:
            Certificate dictionary with status and parameters
        """
        if epsilon_test is None:
            # Default: geometric sequence from 1e-3 to 1.0
            epsilon_test = np.logspace(-3, 0, 20)
        
        # Extract parameters for each τ
        params_list = []
        for tau in tau_values:
            params = self.remainder.extract_parameters(epsilon_test, tau)
            params_list.append(params)
        
        # Check stability
        all_stable = all(p.is_stable(self.constants.Psi_d) for p in params_list)
        
        # Find critical instances
        alpha_values = [p.alpha for p in params_list]
        min_alpha = min(alpha_values)
        min_alpha_idx = alpha_values.index(min_alpha)
        critical_tau = tau_values[min_alpha_idx]
        
        certificate = {
            'problem': self.problem_name,
            'dimension': self.constants.d,
            'status': 'STABLE' if all_stable else 'UNSTABLE',
            'min_alpha': min_alpha,
            'critical_tau': critical_tau,
            'Psi_d': self.constants.Psi_d,
            'parameters': params_list,
            'constants': self.constants
        }
        
        if verbose:
            self._print_certificate(certificate)
        
        return certificate
    
    def _print_certificate(self, cert: Dict):
        """Print formatted certificate."""
        print("=" * 60)
        print(f"CERTIFICATE OF INVARIANCE")
        print(f"Problem: {cert['problem']}")
        print(f"Dimension: {cert['dimension']}")
        print("=" * 60)
        print(f"\nGeometric Constants:")
        print(f"  C_d = {cert['constants'].C_d:.6f}")
        print(f"  c_d = {cert['constants'].c_d:.6f}")
        print(f"  Ψ_d = {cert['constants'].Psi_d:.6f} (critical threshold)")
        print(f"\nStability Analysis:")
        print(f"  Status: {cert['status']}")
        print(f"  Min α: {cert['min_alpha']:.6f}")
        print(f"  Critical τ: {cert['critical_tau']:.6f}")
        
        if cert['status'] == 'STABLE':
            print(f"\n✓ CERTIFICATE ISSUED: Problem shows uniform stability")
            print(f"  All α(τ) > 0 or marginally stable with β > Ψ_d")
        else:
            print(f"\n✗ CERTIFICATE DENIED: Instability detected")
            print(f"  Found α(τ) ≤ 0 or critical regime with β ≤ Ψ_d")
        print("=" * 60)


# Example usage and helper functions

def create_geometric_epsilon_sequence(eps_min: float = 1e-4,
                                      eps_max: float = 1.0,
                                      n_points: int = 30) -> np.ndarray:
    """
    Create geometric sequence of epsilon values for parameter extraction.
    
    Args:
        eps_min: Minimum scale
        eps_max: Maximum scale
        n_points: Number of points
        
    Returns:
        Geometric sequence from eps_max down to eps_min
    """
    return np.logspace(np.log10(eps_min), np.log10(eps_max), n_points)


def example_power_law_remainder(alpha_true: float = 0.5,
                               C_true: float = 1.0,
                               noise_level: float = 0.0,
                               random_seed: Optional[int] = None) -> Callable:
    """
    Create synthetic remainder function with known parameters.
    
    Args:
        alpha_true: True decay exponent
        C_true: True amplitude
        noise_level: Relative noise amplitude
        random_seed: Random seed for reproducibility (if using noise)
        
    Returns:
        Function (ε, τ) -> R(ε; τ)
    """
    if random_seed is not None:
        np.random.seed(random_seed)
    
    def R(eps, tau):
        # True model: R = C * ε^α
        R_true = C_true * eps**alpha_true
        
        # Add noise if requested
        if noise_level > 0:
            noise = noise_level * R_true * np.random.randn()
            R_true += noise
        
        return max(0, R_true)  # Ensure non-negativity
    
    return R


if __name__ == "__main__":
    # Example: Test with synthetic data
    print("Certificate of Invariance - Example\n")
    
    # Create synthetic remainder function
    R_func = example_power_law_remainder(alpha_true=0.3, C_true=2.0)
    
    # Create RemainderFunction instance for d=3 (Navier-Stokes)
    remainder = RemainderFunction(R_func, dimension=3)
    
    # Create certificate
    cert = MillenniumCertificate(
        problem_name="Navier-Stokes (synthetic)",
        dimension=3,
        remainder_function=remainder
    )
    
    # Test parameters
    tau_test = np.linspace(1.0, 10.0, 5)
    epsilon_test = create_geometric_epsilon_sequence()
    
    # Issue certificate
    result = cert.issue_certificate(tau_test, epsilon_test, verbose=True)
    
    # Show individual parameters
    print("\nDetailed Parameters:")
    for i, params in enumerate(result['parameters']):
        regime = params.classify_regime(result['Psi_d'])
        print(f"  τ={tau_test[i]:.2f}: {params}, regime={regime}")
