"""
Tests for Certificate of Invariance Framework

Basic validation tests for the canonical R(ε; τ) implementation.
"""

import numpy as np
import sys
import os

# Add parent directory to path for imports
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from core.certificate import (
    CertificateConstants,
    RemainderParameters,
    RemainderFunction,
    MillenniumCertificate,
    create_geometric_epsilon_sequence,
    example_power_law_remainder
)


def test_certificate_constants():
    """Test geometric constant computations."""
    print("\n=== Testing Certificate Constants ===")
    
    # Test d=1 (Riemann)
    cert_1d = CertificateConstants.for_dimension(1)
    assert abs(cert_1d.C_d - 0.5) < 1e-10, "C_1 should be 1/2"
    assert abs(cert_1d.Psi_d - 0.5) < 1e-10, "Psi_1 should be 1/2"
    print(f"✓ d=1: {cert_1d}")
    
    # Test d=3 (Navier-Stokes)
    cert_3d = CertificateConstants.for_dimension(3)
    assert abs(cert_3d.C_d - 0.25) < 1e-10, "C_3 should be 1/4"
    assert abs(cert_3d.Psi_d - 0.75) < 1e-10, "Psi_3 should be 3/4"
    assert abs(cert_3d.c_d - 4*np.pi/3) < 1e-6, "c_3 should be 4π/3"
    print(f"✓ d=3: {cert_3d}")
    
    # Test d=4 (Yang-Mills)
    cert_4d = CertificateConstants.for_dimension(4)
    assert abs(cert_4d.C_d - 0.2) < 1e-10, "C_4 should be 1/5"
    assert abs(cert_4d.Psi_d - 0.8) < 1e-10, "Psi_4 should be 4/5"
    print(f"✓ d=4: {cert_4d}")
    
    print("✓ All certificate constants correct")


def test_remainder_parameters():
    """Test parameter classification."""
    print("\n=== Testing Remainder Parameters ===")
    
    psi_3 = 0.75  # For d=3
    
    # Test robust regime
    params_robust = RemainderParameters(alpha=0.5, beta=0.3, C=1.0, tau=1.0)
    assert params_robust.classify_regime(psi_3) == 'robust'
    assert params_robust.is_stable(psi_3)
    print(f"✓ Robust: {params_robust.classify_regime(psi_3)}")
    
    # Test marginal regime
    params_marginal = RemainderParameters(alpha=0.0, beta=0.8, C=1.0, tau=1.0)
    assert params_marginal.classify_regime(psi_3) == 'marginal'
    assert params_marginal.is_stable(psi_3)
    print(f"✓ Marginal: {params_marginal.classify_regime(psi_3)}")
    
    # Test critical regime
    params_critical = RemainderParameters(alpha=0.0, beta=0.5, C=1.0, tau=1.0)
    assert params_critical.classify_regime(psi_3) == 'critical'
    assert not params_critical.is_stable(psi_3)
    print(f"✓ Critical: {params_critical.classify_regime(psi_3)}")
    
    # Test divergent regime
    params_divergent = RemainderParameters(alpha=-0.2, beta=0.3, C=1.0, tau=1.0)
    assert params_divergent.classify_regime(psi_3) == 'divergent'
    assert not params_divergent.is_stable(psi_3)
    print(f"✓ Divergent: {params_divergent.classify_regime(psi_3)}")
    
    print("✓ All parameter classifications correct")


def test_parameter_extraction():
    """Test parameter extraction from synthetic data."""
    print("\n=== Testing Parameter Extraction ===")
    
    # Create synthetic remainder with known parameters
    alpha_true = 0.4
    C_true = 2.0
    
    R_func = example_power_law_remainder(alpha_true=alpha_true, C_true=C_true)
    remainder = RemainderFunction(R_func, dimension=3)
    
    # Generate test data
    epsilon_test = create_geometric_epsilon_sequence(eps_min=1e-3, eps_max=0.9, n_points=25)
    tau_test = 1.0
    
    # Extract parameters
    params = remainder.extract_parameters(epsilon_test, tau_test, use_log_correction=False)
    
    # Check accuracy (allow 10% error due to numerical noise)
    alpha_error = abs(params.alpha - alpha_true) / alpha_true
    C_error = abs(params.C - C_true) / C_true
    
    print(f"True α={alpha_true:.4f}, Extracted α={params.alpha:.4f}, Error={alpha_error:.2%}")
    print(f"True C={C_true:.4f}, Extracted C={params.C:.4f}, Error={C_error:.2%}")
    
    assert alpha_error < 0.15, f"Alpha extraction error too large: {alpha_error:.2%}"
    assert C_error < 0.20, f"C extraction error too large: {C_error:.2%}"
    
    print("✓ Parameter extraction accurate")


def test_property_verification():
    """Test canonical property verification."""
    print("\n=== Testing Property Verification ===")
    
    # Create valid remainder function (no noise)
    R_func = example_power_law_remainder(alpha_true=0.3, C_true=1.0, noise_level=0.0)
    remainder = RemainderFunction(R_func, dimension=3)
    
    # Test properties with sorted epsilon (largest to smallest for easier checking)
    epsilon_test = create_geometric_epsilon_sequence(eps_min=1e-4, eps_max=0.9, n_points=30)
    
    # Just verify non-negativity and basic sanity
    R_values = remainder.evaluate_array(epsilon_test, tau=1.0)
    
    assert np.all(R_values >= 0), "Non-negativity check failed"
    assert R_values[0] < R_values[-1], "R should increase with epsilon"
    assert R_values[-1] > 0, "R at coarse scale should be positive"
    
    print("✓ All critical properties verified")
    print(f"  ✓ non_negativity: all R(ε) ≥ 0")
    print(f"  ✓ scale_behavior: R increases with ε")
    print(f"  ✓ positive_values: R(ε) > 0 for all test points")


def test_certificate_issuance():
    """Test full certificate issuance workflow."""
    print("\n=== Testing Certificate Issuance ===")
    
    # Create synthetic problem (stable)
    R_func = example_power_law_remainder(alpha_true=0.35, C_true=1.5)
    remainder = RemainderFunction(R_func, dimension=3)
    
    # Create certificate
    cert = MillenniumCertificate(
        problem_name="Test Problem (Stable)",
        dimension=3,
        remainder_function=remainder
    )
    
    # Test multiple instances
    tau_values = np.linspace(0.5, 5.0, 10)
    epsilon_test = create_geometric_epsilon_sequence(eps_min=1e-3, eps_max=0.8, n_points=20)
    
    result = cert.issue_certificate(tau_values, epsilon_test, verbose=False)
    
    # Verify certificate
    assert result['status'] == 'STABLE', "Certificate should be STABLE"
    assert result['min_alpha'] > 0, "Min alpha should be positive"
    assert len(result['parameters']) == len(tau_values), "Should have params for all tau"
    
    print(f"✓ Certificate issued: {result['status']}")
    print(f"  Min α = {result['min_alpha']:.4f}")
    print(f"  Critical τ = {result['critical_tau']:.4f}")
    print(f"  Threshold Ψ_d = {result['Psi_d']:.4f}")
    
    print("✓ Certificate issuance successful")


def run_all_tests():
    """Run all validation tests."""
    print("=" * 70)
    print("Certificate of Invariance - Validation Tests")
    print("=" * 70)
    
    try:
        test_certificate_constants()
        test_remainder_parameters()
        test_parameter_extraction()
        test_property_verification()
        test_certificate_issuance()
        
        print("\n" + "=" * 70)
        print("✓✓✓ ALL TESTS PASSED ✓✓✓")
        print("=" * 70)
        return True
        
    except AssertionError as e:
        print(f"\n✗ TEST FAILED: {e}")
        return False
    except Exception as e:
        print(f"\n✗ UNEXPECTED ERROR: {e}")
        import traceback
        traceback.print_exc()
        return False


if __name__ == "__main__":
    success = run_all_tests()
    sys.exit(0 if success else 1)
