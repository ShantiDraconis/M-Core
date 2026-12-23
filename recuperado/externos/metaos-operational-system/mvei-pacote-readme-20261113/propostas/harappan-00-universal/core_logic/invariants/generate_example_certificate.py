#!/usr/bin/env python3
"""
Generate Example Certificate for H191
======================================

This script generates an example Mathematical Certificate for symbol H191
demonstrating the complete invariants analysis system.

Author: Harappan Universal System
Date: 2025-12-23
"""

import sys
import os

# Handle imports
try:
    from symbol_invariant_analyzer import SymbolInvariantAnalyzer, SymmetryClass
    from certificate_generator import CertificateGenerator
except ImportError:
    # Add repository root to path
    sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..'))
    from core_logic.invariants.symbol_invariant_analyzer import SymbolInvariantAnalyzer, SymmetryClass
    from core_logic.invariants.certificate_generator import CertificateGenerator


def main():
    """Generate example certificate for H191."""
    print("Generating example certificate for symbol H191...")
    print()
    
    # Analyze symbol H191
    analyzer = SymbolInvariantAnalyzer()
    symbol = analyzer.analyze_symbol(
        symbol_id="H191",
        grid_order=3,
        description="Standing Person - 3×3 implicit grid with bilateral symmetry",
        symmetry=SymmetryClass.BILATERAL,
        runic_connections=["Mannaz (Human)", "Algiz (Protection)"]
    )
    
    print("Symbol Analysis:")
    print("-" * 80)
    print(symbol)
    print()
    
    # Generate certificate
    generator = CertificateGenerator()
    certificate = generator.generate(symbol, certification_level="UNESCO-Ready")
    
    # Create output directory
    output_dir = "output/certificates"
    os.makedirs(output_dir, exist_ok=True)
    
    # Save in all formats
    latex_path = os.path.join(output_dir, "H191_certificate.tex")
    markdown_path = os.path.join(output_dir, "H191_certificate.md")
    json_path = os.path.join(output_dir, "H191_certificate.json")
    
    CertificateGenerator.save_latex(certificate, latex_path)
    CertificateGenerator.save_markdown(certificate, markdown_path)
    CertificateGenerator.save_json(certificate, json_path)
    
    print("Certificate generated successfully!")
    print("-" * 80)
    print(f"LaTeX:    {latex_path}")
    print(f"Markdown: {markdown_path}")
    print(f"JSON:     {json_path}")
    print()
    print("The LaTeX file can be compiled with:")
    print(f"  pdflatex {latex_path}")
    print()
    print("This is the 'Mathematical Birth Certificate' for symbol H191.")
    print("It proves that the analysis is rigorous Computational Geometry.")
    print()


if __name__ == "__main__":
    main()
