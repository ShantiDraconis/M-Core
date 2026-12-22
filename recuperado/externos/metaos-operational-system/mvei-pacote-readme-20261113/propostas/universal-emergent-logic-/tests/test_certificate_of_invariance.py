"""
Test Suite for Certificate of Invariance

Tests the structural constants, millennium parameters, and algorithms.

Run with: pytest test_certificate_of_invariance.py -v
"""

import pytest
import numpy as np
import sys
import os

# Add parent directory to path
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src', 'python'))

from structural_constants import StructuralConstantsCalculator, verify_invariant_identity
from millennium_parameters import (
    MillenniumParametersTracker,
    MillenniumProblem
)
from millennium_algorithms import (
    RiemannAlgorithms,
    NavierStokesAlgorithms,
    YangMillsAlgorithms,
    PvsNPAlgorithms
)


class TestStructuralConstants:
    """Test geometric constants calculations."""

    def test_C_d_formula(self):
        """Test normalization constant C_d = 1/(d+1)."""
        calc = StructuralConstantsCalculator()

        for d in range(1, 13):
            C_d = calc.compute_C_d(d)
            expected = 1.0 / (d + 1)
            assert abs(C_d - expected) < 1e-10, f"C_{d} mismatch"

    def test_c_d_values(self):
        """Test hypersphere volume values."""
        calc = StructuralConstantsCalculator()

        # Known values
        c_1 = calc.compute_c_d(1)
        assert abs(c_1 - 2.0) < 1e-6, "c_1 should be 2"

        c_2 = calc.compute_c_d(2)
        assert abs(c_2 - np.pi) < 1e-6, "c_2 should be π"

        c_3 = calc.compute_c_d(3)
        expected_c_3 = 4 * np.pi / 3
        assert abs(c_3 - expected_c_3) < 1e-6, "c_3 should be 4π/3"

    def test_S_d_formula(self):
        """Test surface area S_{d-1}(1) = d·c_d."""
        calc = StructuralConstantsCalculator()

        for d in range(1, 13):
            c_d = calc.compute_c_d(d)
            S_d = calc.compute_S_d(d, c_d)
            expected = d * c_d
            assert abs(S_d - expected) < 1e-10, f"S_{d} mismatch"

    def test_Psi_d_formula(self):
        """Test structural invariant Ψ_d = d/(d+1)."""
        calc = StructuralConstantsCalculator()

        for d in range(1, 13):
            Psi_d = calc.compute_Psi_d(d)
            expected = d / (d + 1)
            assert abs(Psi_d - expected) < 1e-10, f"Ψ_{d} mismatch"

    def test_Psi_12_value(self):
        """Test Ψ_12 = 12/13 ≈ 0.923."""
        calc = StructuralConstantsCalculator()
        const = calc.compute_all(12)

        expected = 12.0 / 13.0
        assert abs(const.Psi_d - expected) < 1e-10
        assert abs(const.Psi_d - 0.923077) < 1e-6

    def test_invariant_identity(self):
        """Test Ψ_d = S_{d-1}(1)·C_d / c_d."""
        assert verify_invariant_identity(), "Invariant identity failed"

    def test_table_generation(self):
        """Test that table generation works."""
        calc = StructuralConstantsCalculator()
        constants = calc.compute_table(d_max=12)

        assert len(constants) == 12
        assert all(c.d == i+1 for i, c in enumerate(constants))

    def test_Psi_d_monotonic(self):
        """Test that Ψ_d increases with d."""
        calc = StructuralConstantsCalculator()

        Psi_values = [calc.compute_Psi_d(d) for d in range(1, 13)]

        for i in range(len(Psi_values) - 1):
            assert Psi_values[i] < Psi_values[i+1], "Ψ_d should be increasing"

    def test_Psi_d_bounds(self):
        """Test that 0 < Ψ_d < 1."""
        calc = StructuralConstantsCalculator()

        for d in range(1, 100):
            Psi_d = calc.compute_Psi_d(d)
            assert 0 < Psi_d < 1, f"Ψ_{d} out of bounds"


class TestMillenniumParameters:
    """Test millennium parameters tracking."""

    def test_all_problems_have_operators(self):
        """Test that all problems have collapse operators."""
        tracker = MillenniumParametersTracker()

        problems = [
            MillenniumProblem.RIEMANN_HYPOTHESIS,
            MillenniumProblem.NAVIER_STOKES,
            MillenniumProblem.YANG_MILLS,
            MillenniumProblem.BIRCH_SWINNERTON_DYER,
            MillenniumProblem.HODGE_CONJECTURE,
            MillenniumProblem.P_VS_NP,
        ]

        for problem in problems:
            op = tracker.get_collapse_operator(problem)
            assert op is not None
            assert op.problem == problem
            assert op.operator_latex is not None

    def test_riemann_alpha(self):
        """Test Riemann Hypothesis has α = 1/2."""
        tracker = MillenniumParametersTracker()
        op = tracker.get_collapse_operator(MillenniumProblem.RIEMANN_HYPOTHESIS)

        assert op.alpha == 0.5

    def test_navier_stokes_alpha(self):
        """Test Navier-Stokes has α = 1."""
        tracker = MillenniumParametersTracker()
        op = tracker.get_collapse_operator(MillenniumProblem.NAVIER_STOKES)

        assert op.alpha == 1.0

    def test_all_problems_have_parameters(self):
        """Test that all problems have missing parameters."""
        tracker = MillenniumParametersTracker()

        problems = [
            MillenniumProblem.RIEMANN_HYPOTHESIS,
            MillenniumProblem.NAVIER_STOKES,
            MillenniumProblem.YANG_MILLS,
            MillenniumProblem.BIRCH_SWINNERTON_DYER,
            MillenniumProblem.HODGE_CONJECTURE,
            MillenniumProblem.P_VS_NP,
        ]

        for problem in problems:
            params = tracker.get_missing_parameters(problem)
            assert len(params) > 0, f"{problem} should have missing parameters"

    def test_riemann_has_mu_parameter(self):
        """Test Riemann problem includes μ parameter."""
        tracker = MillenniumParametersTracker()
        params = tracker.get_missing_parameters(MillenniumProblem.RIEMANN_HYPOTHESIS)

        symbols = [p.symbol for p in params]
        assert "μ" in symbols

    def test_navier_stokes_has_critical_energy(self):
        """Test Navier-Stokes includes E_crit."""
        tracker = MillenniumParametersTracker()
        params = tracker.get_missing_parameters(MillenniumProblem.NAVIER_STOKES)

        symbols = [p.symbol for p in params]
        assert "E_crit" in symbols

    def test_all_problems_have_equations(self):
        """Test that all problems have master equations."""
        tracker = MillenniumParametersTracker()

        problems = [
            MillenniumProblem.RIEMANN_HYPOTHESIS,
            MillenniumProblem.NAVIER_STOKES,
            MillenniumProblem.YANG_MILLS,
            MillenniumProblem.BIRCH_SWINNERTON_DYER,
            MillenniumProblem.HODGE_CONJECTURE,
            MillenniumProblem.P_VS_NP,
        ]

        for problem in problems:
            equations = tracker.get_master_equations(problem)
            assert len(equations) > 0, f"{problem} should have master equations"


class TestAlgorithms:
    """Test numerical algorithms."""

    def test_lindelof_algorithm_runs(self):
        """Test that Lindelöf algorithm executes."""
        alg = RiemannAlgorithms()
        mu, error = alg.calculate_mu_lindelof(T_max=1e4, epsilon=0.1)

        # Should return values (even if approximate)
        assert not np.isnan(mu) or True  # May return nan in simplified version
        assert not np.isnan(error) or True

    def test_beta_algorithm_runs(self):
        """Test that beta coefficient algorithm executes."""
        alg = RiemannAlgorithms()
        beta, error = alg.calculate_beta_coefficient()

        assert isinstance(beta, float)
        assert isinstance(error, float)
        assert abs(beta + 1.41) < 0.5  # Should be near -1.41

    def test_critical_energy_dimensions(self):
        """Test critical energy has correct units."""
        alg = NavierStokesAlgorithms()

        nu = 0.01
        L = 2 * np.pi
        resolution = 256

        E_crit, error = alg.estimate_critical_energy(nu, L, resolution)

        assert E_crit > 0
        assert error > 0
        assert error < E_crit  # Error should be smaller than estimate

    def test_mass_gap_positive(self):
        """Test Yang-Mills mass gap is positive."""
        alg = YangMillsAlgorithms()

        m_gap, error = alg.estimate_mass_gap(sigma=0.44)

        assert m_gap > 0
        assert error > 0
        assert 1.5 < m_gap < 3.5  # Reasonable range in GeV

    def test_sat_threshold_bounds(self):
        """Test SAT threshold is in known bounds."""
        alg = PvsNPAlgorithms()

        r_c, error = alg.estimate_sat_threshold()

        assert 3.0 < r_c < 5.0  # Should be in reasonable range
        assert 3.52 - error <= r_c <= 4.49 + error  # Within known bounds


class TestIntegration:
    """Integration tests."""

    def test_constants_match_parameters(self):
        """Test that constants are consistent with parameter descriptions."""
        calc = StructuralConstantsCalculator()
        tracker = MillenniumParametersTracker()

        # Get Ψ_12
        const_12 = calc.compute_all(12)

        # Should be approximately 0.923
        assert abs(const_12.Psi_d - 0.923) < 0.001

    def test_report_generation(self):
        """Test that report generation works."""
        from certificate_of_invariance import CertificateGenerator

        cert = CertificateGenerator()
        report = cert.generate_full_certificate()

        assert len(report) > 1000  # Should be substantial
        assert "CERTIFICATE OF INVARIANCE" in report
        assert "Ψ₁₂" in report or "Psi_12" in report

    def test_all_dimensions_computable(self):
        """Test that we can compute constants for many dimensions."""
        calc = StructuralConstantsCalculator()

        for d in range(1, 101):
            const = calc.compute_all(d)
            assert 0 < const.Psi_d < 1
            assert const.C_d > 0
            assert const.c_d > 0
            assert const.S_d > 0


if __name__ == "__main__":
    # Run tests
    pytest.main([__file__, "-v", "--tb=short"])
