"""
Certificate generation for Alpha Inverse analysis.

Generates comprehensive reports including:
- α and β extraction results
- Energy functional ℰ^(1) computation
- Stability classification
- Singularity detection
- Global supremum K
"""

import numpy as np
from dataclasses import dataclass, field
from typing import List, Optional, Dict, Any
from datetime import datetime
import json

from .core import (
    compute_alpha_beta,
    compute_energy_d1,
    classify_stability,
    detect_singularity,
    compute_supremum_K,
    AlphaBetaResult,
    StabilityClass,
)
from .remainder import AbstractRemainder


@dataclass
class CertificateResult:
    """Complete certificate for Alpha Inverse analysis."""
    
    # Metadata
    problem_name: str
    timestamp: str
    framework_version: str = "1.0.0"
    
    # Parameters
    tau_values: List[float] = field(default_factory=list)
    epsilon_range: tuple = (0.001, 1.0)
    num_epsilon_points: int = 50
    
    # Results per tau
    alpha_values: List[float] = field(default_factory=list)
    beta_values: List[Optional[float]] = field(default_factory=list)
    C_values: List[float] = field(default_factory=list)
    energy_values: List[float] = field(default_factory=list)
    stability_classes: List[str] = field(default_factory=list)
    singularities: List[tuple] = field(default_factory=list)
    
    # Global statistics
    min_alpha: Optional[float] = None
    max_alpha: Optional[float] = None
    mean_alpha: Optional[float] = None
    supremum_K: Optional[float] = None
    supremum_K_tau: Optional[float] = None
    
    # Verdict
    overall_stability: Optional[str] = None
    has_singularities: bool = False
    is_stable: bool = True
    
    # Recommendations
    recommendations: List[str] = field(default_factory=list)
    
    def to_dict(self) -> Dict[str, Any]:
        """Convert to dictionary for JSON export."""
        # Helper to convert numpy types to Python types
        def convert_value(v):
            if isinstance(v, (np.integer, np.int64, np.int32)):
                return int(v)
            elif isinstance(v, (np.floating, np.float64, np.float32)):
                return float(v)
            elif isinstance(v, np.ndarray):
                return v.tolist()
            elif v is None:
                return None
            return v
        
        return {
            "metadata": {
                "problem_name": self.problem_name,
                "timestamp": self.timestamp,
                "framework_version": self.framework_version,
            },
            "parameters": {
                "tau_values": [convert_value(t) for t in self.tau_values],
                "epsilon_range": tuple(convert_value(x) for x in self.epsilon_range),
                "num_epsilon_points": convert_value(self.num_epsilon_points),
            },
            "results": {
                "alpha_values": [convert_value(a) for a in self.alpha_values],
                "beta_values": [convert_value(b) for b in self.beta_values],
                "C_values": [convert_value(c) for c in self.C_values],
                "energy_values": [convert_value(e) for e in self.energy_values],
                "stability_classes": self.stability_classes,
                "singularities": [
                    {"tau": convert_value(s[0]), "is_singular": bool(s[1]), "message": s[2]}
                    for s in self.singularities
                ],
            },
            "statistics": {
                "min_alpha": convert_value(self.min_alpha),
                "max_alpha": convert_value(self.max_alpha),
                "mean_alpha": convert_value(self.mean_alpha),
                "supremum_K": convert_value(self.supremum_K),
                "supremum_K_tau": convert_value(self.supremum_K_tau),
            },
            "verdict": {
                "overall_stability": self.overall_stability,
                "has_singularities": self.has_singularities,
                "is_stable": self.is_stable,
            },
            "recommendations": self.recommendations,
        }
    
    def to_json(self, filepath: Optional[str] = None) -> str:
        """Export to JSON."""
        json_str = json.dumps(self.to_dict(), indent=2)
        if filepath:
            with open(filepath, 'w') as f:
                f.write(json_str)
        return json_str
    
    def to_markdown(self) -> str:
        """Generate markdown report."""
        lines = [
            f"# Alpha Inverse Certificate: {self.problem_name}",
            "",
            f"**Generated:** {self.timestamp}",
            f"**Framework Version:** {self.framework_version}",
            "",
            "## Parameters",
            "",
            f"- τ range: [{min(self.tau_values):.2f}, {max(self.tau_values):.2f}]",
            f"- ε range: [{self.epsilon_range[0]}, {self.epsilon_range[1]}]",
            f"- Number of ε points: {self.num_epsilon_points}",
            f"- Number of τ points: {len(self.tau_values)}",
            "",
            "## Global Statistics",
            "",
            f"- **min α(τ):** {self.min_alpha:.6f}",
            f"- **max α(τ):** {self.max_alpha:.6f}",
            f"- **mean α(τ):** {self.mean_alpha:.6f}",
            f"- **Supremum K = sup_τ ℰ^(1)(τ):** {self.supremum_K:.6e}",
            f"- **K achieved at τ =** {self.supremum_K_tau:.2f}",
            "",
            "## Stability Classification",
            "",
            f"**Overall Stability:** {self.overall_stability}",
            "",
            "### Distribution of Stability Classes",
            "",
        ]
        
        # Count stability classes
        class_counts = {}
        for sc in self.stability_classes:
            class_counts[sc] = class_counts.get(sc, 0) + 1
        
        for cls, count in sorted(class_counts.items()):
            lines.append(f"- {cls}: {count} ({100*count/len(self.stability_classes):.1f}%)")
        
        lines.extend([
            "",
            "## Singularity Detection",
            "",
            f"**Singularities Detected:** {'Yes' if self.has_singularities else 'No'}",
            "",
        ])
        
        if self.has_singularities:
            lines.append("### Singular Points:")
            lines.append("")
            for tau, is_sing, msg in self.singularities:
                if is_sing:
                    lines.append(f"- τ = {tau:.2f}: {msg}")
            lines.append("")
        
        lines.extend([
            "## Verdict",
            "",
            f"**System is {'STABLE' if self.is_stable else 'UNSTABLE'}**",
            "",
        ])
        
        if not self.is_stable:
            lines.append("⚠️ **WARNING:** System exhibits instability or critical behavior.")
            lines.append("")
        
        if self.recommendations:
            lines.extend([
                "## Recommendations",
                "",
            ])
            for rec in self.recommendations:
                lines.append(f"- {rec}")
            lines.append("")
        
        lines.extend([
            "## Decision Criteria (d=1)",
            "",
            "The energy functional is:",
            "",
            "```",
            "ℰ^(1)[R(·; τ)] := (1/2) ∫_0^1 (R(ε; τ)² / ε) dε",
            "```",
            "",
            "With multiescale form:",
            "",
            "```",
            "R(ε; τ) ~ C(τ) ε^α(τ) (log(1/ε))^(-β(τ))",
            "```",
            "",
            "### Convergence Rules:",
            "",
            "- **α > 0:** ℰ^(1) < ∞ (converges)",
            "- **α = 0, β > 1/2:** ℰ^(1) < ∞ (marginal stability)",
            "- **α = 0, β ≤ 1/2:** ℰ^(1) → ∞ (critical collapse)",
            "- **α < 0:** ℰ^(1) → ∞ (explosive collapse)",
            "",
            "### Stability Classes:",
            "",
            "| Class | Definition | Meaning |",
            "|-------|------------|---------|",
            "| Super-Stable | α ≥ 1 | Linear or better decay |",
            "| Regular | 0 < α < 1 | Power-law convergence |",
            "| Marginal Stable | α = 0, β > 0.5 | Logarithmic convergence |",
            "| Critical Collapse | α = 0, β ≤ 0.5 | System breaks down |",
            "| Explosive Collapse | α < 0 | Unbounded growth |",
            "",
        ])
        
        return "\n".join(lines)


def generate_certificate(
    remainder: AbstractRemainder,
    tau_values: np.ndarray,
    epsilon_range: tuple = (0.001, 1.0),
    num_epsilon_points: int = 50,
    singularity_threshold: float = 0.1,
    method: str = "regression",
    verbose: bool = True
) -> CertificateResult:
    """
    Generate complete certificate for Alpha Inverse analysis.
    
    Args:
        remainder: Remainder calculator (RiemannRemainder, NavierStokesRemainder, etc.)
        tau_values: Array of τ (time/parameter) values to analyze
        epsilon_range: (min_ε, max_ε) for scale analysis
        num_epsilon_points: Number of ε points (logarithmically spaced)
        singularity_threshold: Alert threshold for α
        method: Method for α/β extraction ("lhopital" or "regression")
        verbose: Print progress
    
    Returns:
        CertificateResult with complete analysis
    """
    if verbose:
        print(f"=== Alpha Inverse Certificate Generation ===")
        print(f"Problem: {remainder.get_name()}")
        print(f"τ range: [{tau_values[0]:.2f}, {tau_values[-1]:.2f}] ({len(tau_values)} points)")
        print(f"ε range: [{epsilon_range[0]}, {epsilon_range[1]}] ({num_epsilon_points} points)")
        print()
    
    # Generate epsilon values (logarithmically spaced)
    epsilon_values = np.logspace(
        np.log10(epsilon_range[0]),
        np.log10(epsilon_range[1]),
        num_epsilon_points
    )
    
    # Initialize certificate
    cert = CertificateResult(
        problem_name=remainder.get_name(),
        timestamp=datetime.now().isoformat(),
        tau_values=tau_values.tolist(),
        epsilon_range=epsilon_range,
        num_epsilon_points=num_epsilon_points,
    )
    
    # Analyze each tau value
    for i, tau in enumerate(tau_values):
        if verbose:
            print(f"Analyzing τ = {tau:.4f} ({i+1}/{len(tau_values)})...")
        
        # Compute remainder for all epsilon values
        R_values = remainder.compute_array(epsilon_values, tau)
        
        # Extract α and β
        try:
            result = compute_alpha_beta(epsilon_values, R_values, method=method)
            
            cert.alpha_values.append(result.alpha)
            cert.beta_values.append(result.beta)
            cert.C_values.append(result.C)
            cert.stability_classes.append(result.stability_class.value)
            
            # Compute energy
            energy = compute_energy_d1(
                epsilon_values, R_values,
                alpha=result.alpha,
                beta=result.beta,
                C=result.C
            )
            cert.energy_values.append(energy)
            
            # Detect singularities
            is_singular, message = detect_singularity(
                result.alpha,
                result.beta,
                threshold=singularity_threshold
            )
            cert.singularities.append((tau, is_singular, message))
            
            if is_singular:
                cert.has_singularities = True
                if verbose:
                    print(f"  {message}")
            
            if verbose:
                print(f"  α = {result.alpha:.6f}, β = {result.beta if result.beta else 'N/A'}")
                print(f"  ℰ^(1) = {energy:.6e}")
                print(f"  Class: {result.stability_class.value}")
        
        except Exception as e:
            if verbose:
                print(f"  Error: {e}")
            cert.alpha_values.append(np.nan)
            cert.beta_values.append(None)
            cert.C_values.append(np.nan)
            cert.energy_values.append(np.inf)
            cert.stability_classes.append("error")
            cert.singularities.append((tau, True, f"Computation error: {e}"))
            cert.has_singularities = True
    
    # Compute global statistics
    valid_alphas = [a for a in cert.alpha_values if not np.isnan(a)]
    valid_energies = [e for e in cert.energy_values if np.isfinite(e)]
    
    if valid_alphas:
        cert.min_alpha = min(valid_alphas)
        cert.max_alpha = max(valid_alphas)
        cert.mean_alpha = np.mean(valid_alphas)
    
    if valid_energies:
        K, argmax = compute_supremum_K(
            np.array(tau_values),
            np.array(cert.energy_values)
        )
        cert.supremum_K = K
        cert.supremum_K_tau = tau_values[argmax]
    
    # Determine overall stability
    if cert.min_alpha is not None:
        if cert.min_alpha < 0:
            cert.overall_stability = "Explosive Collapse"
            cert.is_stable = False
        elif cert.min_alpha < singularity_threshold:
            cert.overall_stability = "Critical/Near-Singular"
            cert.is_stable = False
        elif cert.min_alpha < 0.5:
            cert.overall_stability = "Marginal"
            cert.is_stable = True
        elif cert.min_alpha < 1.0:
            cert.overall_stability = "Regular"
            cert.is_stable = True
        else:
            cert.overall_stability = "Super-Stable"
            cert.is_stable = True
    
    # Generate recommendations
    if not cert.is_stable:
        cert.recommendations.append(
            "System exhibits critical behavior. Investigate singular points."
        )
    
    if cert.min_alpha is not None and cert.min_alpha < 0.5:
        cert.recommendations.append(
            "Minimum α < 0.5 suggests potential issues with convergence."
        )
    
    if cert.supremum_K is not None and np.isinf(cert.supremum_K):
        cert.recommendations.append(
            "Energy supremum is infinite - system is unstable."
        )
        cert.is_stable = False
    
    if cert.has_singularities:
        sing_count = sum(1 for _, is_sing, _ in cert.singularities if is_sing)
        cert.recommendations.append(
            f"Detected {sing_count} singular or near-singular points. Review carefully."
        )
    
    if verbose:
        print()
        print("=== Certificate Summary ===")
        print(f"Overall Stability: {cert.overall_stability}")
        if cert.min_alpha is not None:
            print(f"α range: [{cert.min_alpha:.6f}, {cert.max_alpha:.6f}]")
        else:
            print(f"α range: No valid data")
        if cert.supremum_K is not None:
            print(f"Supremum K: {cert.supremum_K:.6e}")
        else:
            print(f"Supremum K: No valid data")
        print(f"Singularities: {cert.has_singularities}")
        print()
    
    return cert
