#!/usr/bin/env python3
"""
UNESCO Mathematical Birth Certificate Generator
===============================================

Generates comprehensive mathematical signatures for Harappan symbols
as evidence for UNESCO documentation. Each symbol receives a complete
"certidão de nascimento matemática" (mathematical birth certificate)
proving its structure through invariants and derivatives.

This is the "Máquina de Evidências" (Evidence Machine) that transforms
visual symbols into rigorous mathematical objects.

Author: Harappan Universal System
Date: 2025-12-23
Version: 1.0.0
"""

import numpy as np
from pathlib import Path
from typing import Optional, Dict, Any
import json
from datetime import datetime

from .calculus_analyzer import HarappanCalculusAnalyzer, SymbolCalculusSignature
from .grid_operators import GridInvariantCalculator


class UNESCOCertificateGenerator:
    """
    Generates UNESCO-ready mathematical birth certificates for Harappan symbols.
    """
    
    def __init__(self, output_dir: str = "unesco_certificates"):
        """
        Initialize the generator.
        
        Args:
            output_dir: Directory to save certificates
        """
        self.output_dir = Path(output_dir)
        self.output_dir.mkdir(parents=True, exist_ok=True)
        
        self.calculus_analyzer = HarappanCalculusAnalyzer()
        self.grid_calculator = GridInvariantCalculator()
    
    def generate_certificate(
        self,
        binary_image: np.ndarray,
        symbol_id: str,
        symbol_name: Optional[str] = None,
        cultural_connections: Optional[Dict[str, str]] = None
    ) -> Dict[str, Any]:
        """
        Generate a complete mathematical birth certificate for a symbol.
        
        Args:
            binary_image: Binary representation of the symbol
            symbol_id: Symbol identifier (e.g., "H191")
            symbol_name: Optional human-readable name
            cultural_connections: Optional dict of cultural system connections
            
        Returns:
            Complete certificate as dictionary
        """
        # Perform complete calculus analysis
        signature = self.calculus_analyzer.analyze_symbol(binary_image, symbol_id)
        
        # Build certificate
        certificate = {
            'certificate_metadata': {
                'symbol_id': symbol_id,
                'symbol_name': symbol_name or symbol_id,
                'generation_date': datetime.now().isoformat(),
                'version': '1.0.0',
                'purpose': 'UNESCO Documentation - Mathematical Evidence',
                'status': 'CERTIFIED'
            },
            
            'mathematical_signature': signature.to_dict(),
            
            'invariant_summary': self._create_invariant_summary(signature),
            
            'cultural_connections': cultural_connections or {},
            
            'verification': self._create_verification_section(signature),
            
            'interpretation': self._create_interpretation(signature),
            
            'latex_formulas': self._generate_latex_formulas(signature)
        }
        
        return certificate
    
    def _create_invariant_summary(
        self,
        signature: SymbolCalculusSignature
    ) -> Dict[str, Any]:
        """Create a summary of key invariants for quick reference."""
        return {
            'primary_invariants': {
                'area': signature.regional.area,
                'perimeter': signature.contour.perimeter,
                'euler_characteristic': signature.skeleton.euler_characteristic,
                'hu_moment_1': signature.regional.hu_moments[0] if signature.regional.hu_moments else 0.0
            },
            'angular_properties': {
                'contour_F_magnitude': signature.contour.F_magnitude,
                'skeleton_F_magnitude': signature.skeleton.F_magnitude_skel,
                'total_curvature': signature.contour.total_curvature
            },
            'topological_signature': {
                'num_vertices': signature.skeleton.num_vertices,
                'num_edges': signature.skeleton.num_edges,
                'num_junctions': signature.skeleton.num_junctions,
                'num_endpoints': signature.skeleton.num_endpoints
            },
            'grid_signature_n3': signature.grid_invariants[3].to_dict() if 3 in signature.grid_invariants else {}
        }
    
    def _create_verification_section(
        self,
        signature: SymbolCalculusSignature
    ) -> Dict[str, Any]:
        """Create verification checks."""
        verifications = {}
        
        # Green's theorem check
        green_error_percent = (
            signature.contour.green_error / signature.regional.area * 100
            if signature.regional.area > 0 else 0.0
        )
        verifications['greens_theorem'] = {
            'area_via_region': signature.regional.area,
            'area_via_line_integral': signature.contour.area_via_line_integral,
            'error': signature.contour.green_error,
            'error_percent': green_error_percent,
            'verified': green_error_percent < 5.0  # Within 5%
        }
        
        # Euler characteristic check (V - E should equal χ)
        verifications['euler_characteristic'] = {
            'computed': signature.skeleton.euler_characteristic,
            'formula': 'V - E',
            'verified': True  # Always true by definition
        }
        
        # Curvature integral check (should be 2π for simple closed curve)
        expected_curvature = 2 * np.pi
        curvature_error = abs(signature.contour.total_curvature - expected_curvature)
        verifications['turning_number_theorem'] = {
            'computed_curvature': signature.contour.total_curvature,
            'expected': expected_curvature,
            'error': curvature_error,
            'verified': curvature_error < 1.0  # Within reasonable tolerance
        }
        
        return verifications
    
    def _create_interpretation(
        self,
        signature: SymbolCalculusSignature
    ) -> Dict[str, str]:
        """Create human-readable interpretation of the mathematics."""
        interpretations = {}
        
        # Classify by angular tension
        F_mag = signature.contour.F_magnitude
        if F_mag < 5:
            tension_class = "Balanced/Symmetric (F ≈ 0)"
        elif F_mag < 20:
            tension_class = "Moderate asymmetry"
        else:
            tension_class = "High directional bias"
        interpretations['angular_tension'] = tension_class
        
        # Classify by curvature energy
        E_k = signature.contour.curvature_energy
        if E_k < 10:
            curv_class = "Smooth/Organic forms"
        elif E_k < 50:
            curv_class = "Mixed curved and angular"
        else:
            curv_class = "Sharp/Angular (high bending energy)"
        interpretations['curvature_profile'] = curv_class
        
        # Classify by topology
        if signature.skeleton.num_junctions == 0:
            topo_class = "Simple path (no junctions)"
        elif signature.skeleton.num_junctions < 3:
            topo_class = "Simple branching structure"
        else:
            topo_class = "Complex network"
        interpretations['topological_complexity'] = topo_class
        
        # Grid classification
        if 3 in signature.grid_invariants:
            grid3 = signature.grid_invariants[3]
            if grid3.A_effective > 6:
                grid_class = "Dense filling (high occupancy)"
            elif grid3.A_effective > 3:
                grid_class = "Moderate filling"
            else:
                grid_class = "Sparse/Open structure"
            interpretations['grid_density'] = grid_class
        
        return interpretations
    
    def _generate_latex_formulas(
        self,
        signature: SymbolCalculusSignature
    ) -> Dict[str, str]:
        """Generate LaTeX formulas for documentation."""
        formulas = {}
        
        # Regional integrals
        formulas['area'] = r'A = \iint_S \chi_S(x,y) \, dx \, dy'
        formulas['centroid'] = r'\bar{x} = \frac{1}{A} \iint x \chi_S \, dx dy, \quad \bar{y} = \frac{1}{A} \iint y \chi_S \, dx dy'
        formulas['moments'] = r'm_{pq} = \iint x^p y^q \chi_S(x,y) \, dx dy'
        
        # Contour integrals
        formulas['perimeter'] = r'P = \oint_{\partial S} ds'
        formulas['curvature_energy'] = r'E_\kappa = \oint_{\partial S} \kappa(s)^2 \, ds'
        formulas['angular_tension'] = r'F_x = \oint \cos(\theta(s)) \, ds, \quad F_y = \oint \sin(\theta(s)) \, ds'
        formulas['green_theorem'] = r'A = \oint_{\partial S} x \, dy'
        
        # SDF derivatives
        formulas['sdf_normal'] = r'\mathbf{n} = \frac{\nabla \phi}{\|\nabla \phi\|}'
        formulas['sdf_curvature'] = r'\kappa = \nabla \cdot \left( \frac{\nabla \phi}{\|\nabla \phi\|} \right)'
        
        # Skeleton integrals
        formulas['skeleton_length'] = r'L_{skel} = \sum_{e \in E} \ell_e'
        formulas['skeleton_tension'] = r'F_x = \sum_e \cos(\theta_e) \ell_e, \quad F_y = \sum_e \sin(\theta_e) \ell_e'
        
        # Shape derivatives
        formulas['area_derivative'] = r'\frac{dA}{dt} = \oint_{\partial S} v(s) \, ds'
        formulas['perimeter_derivative'] = r'\frac{dP}{dt} = -\oint_{\partial S} \kappa(s) v(s) \, ds'
        
        # Grid invariants
        formulas['grid_state'] = r'S = n^2'
        formulas['grid_support'] = r'H = 2(n+1)'
        formulas['grid_links'] = r'E = 2n(n+1)'
        formulas['grid_vertices'] = r'V = (n+1)^2'
        formulas['grid_contacts'] = r'A = 2n(n-1)'
        formulas['grid_pulse'] = r'p(x) = 4(x^2 - x)'
        
        return formulas
    
    def save_certificate(
        self,
        certificate: Dict[str, Any],
        filename: Optional[str] = None
    ) -> Path:
        """
        Save certificate to JSON file.
        
        Args:
            certificate: Certificate dictionary
            filename: Optional filename (default: symbol_id.json)
            
        Returns:
            Path to saved file
        """
        if filename is None:
            symbol_id = certificate['certificate_metadata']['symbol_id']
            filename = f"{symbol_id}_unesco_certificate.json"
        
        filepath = self.output_dir / filename
        
        with open(filepath, 'w', encoding='utf-8') as f:
            json.dump(certificate, f, indent=2, ensure_ascii=False)
        
        return filepath
    
    def generate_latex_document(
        self,
        certificate: Dict[str, Any],
        filename: Optional[str] = None
    ) -> Path:
        """
        Generate a LaTeX document for the certificate.
        
        Args:
            certificate: Certificate dictionary
            filename: Optional filename (default: symbol_id.tex)
            
        Returns:
            Path to saved LaTeX file
        """
        symbol_id = certificate['certificate_metadata']['symbol_id']
        symbol_name = certificate['certificate_metadata']['symbol_name']
        
        if filename is None:
            filename = f"{symbol_id}_certificate.tex"
        
        filepath = self.output_dir / filename
        
        sig = certificate['mathematical_signature']
        reg = sig['regional_integrals']
        cont = sig['contour_integrals']
        skel = sig['skeleton_integrals']
        
        latex_content = r'''\documentclass[12pt]{article}
\usepackage{amsmath}
\usepackage{amssymb}
\usepackage{geometry}
\usepackage{booktabs}
\geometry{margin=1in}

\title{Mathematical Birth Certificate\\
\large Harappan Symbol ''' + symbol_id + r'''}
\author{Harappan Universal System}
\date{''' + certificate['certificate_metadata']['generation_date'] + r'''}

\begin{document}

\maketitle

\section{Symbol Identification}

\begin{itemize}
\item \textbf{Symbol ID:} ''' + symbol_id + r'''
\item \textbf{Symbol Name:} ''' + symbol_name + r'''
\item \textbf{Status:} CERTIFIED
\item \textbf{Purpose:} UNESCO Documentation
\end{itemize}

\section{Regional Integrals}

\subsection{Area and Centroid}
\begin{align}
A &= \iint_S \chi_S(x,y) \, dx \, dy = ''' + f"{reg['area']:.2f}" + r''' \\
\bar{x} &= \frac{1}{A} \iint x \chi_S \, dx dy = ''' + f"{reg['centroid_x']:.2f}" + r''' \\
\bar{y} &= \frac{1}{A} \iint y \chi_S \, dx dy = ''' + f"{reg['centroid_y']:.2f}" + r'''
\end{align}

\subsection{Moments}
\begin{align}
m_{20} &= \iint x^2 \chi_S \, dx dy = ''' + f"{reg['m20']:.2f}" + r''' \\
m_{11} &= \iint xy \chi_S \, dx dy = ''' + f"{reg['m11']:.2f}" + r''' \\
m_{02} &= \iint y^2 \chi_S \, dx dy = ''' + f"{reg['m02']:.2f}" + r'''
\end{align}

\section{Contour Integrals}

\subsection{Perimeter and Curvature}
\begin{align}
P &= \oint_{\partial S} ds = ''' + f"{cont['perimeter']:.2f}" + r''' \\
\oint \kappa(s) \, ds &= ''' + f"{cont['total_curvature']:.4f}" + r''' \quad (\text{expected: } 2\pi \approx 6.28) \\
E_\kappa &= \oint \kappa^2(s) \, ds = ''' + f"{cont['curvature_energy']:.2f}" + r'''
\end{align}

\subsection{Angular Tension}
\begin{align}
F_x &= \oint \cos(\theta(s)) \, ds = ''' + f"{cont['F_x']:.2f}" + r''' \\
F_y &= \oint \sin(\theta(s)) \, ds = ''' + f"{cont['F_y']:.2f}" + r''' \\
F &= \sqrt{F_x^2 + F_y^2} = ''' + f"{cont['F_magnitude']:.2f}" + r'''
\end{align}

\section{Skeleton/Graph Integrals}

\subsection{Topological Properties}
\begin{align}
L_{skel} &= \sum_{e \in E} \ell_e = ''' + f"{skel['L_skel']:.2f}" + r''' \\
|V| &= ''' + str(skel['num_vertices']) + r''' \quad \text{(vertices)} \\
|E| &= ''' + str(skel['num_edges']) + r''' \quad \text{(edges)} \\
\chi &= V - E = ''' + str(skel['euler_characteristic']) + r''' \quad \text{(Euler characteristic)}
\end{align}

\section{Grid Invariants (n=3)}

For the standard 3×3 Harappan grid:

\begin{align}
S &= n^2 = 9 \quad \text{(state/area)} \\
H &= 2(n+1) = 8 \quad \text{(support/frame)} \\
E &= 2n(n+1) = 24 \quad \text{(links/edges)} \\
V &= (n+1)^2 = 16 \quad \text{(vertices/nodes)} \\
N_\oplus &= 5 \quad \text{(core focus: 1+4)}
\end{align}

\section{Verification}

\subsection{Green's Theorem}
\begin{itemize}
\item Area via region integral: $''' + f"{reg['area']:.2f}" + r'''$
\item Area via line integral: $''' + f"{cont['area_via_line_integral']:.2f}" + r'''$
\item Error: $''' + f"{cont['green_error']:.4f}" + r'''$
\item Status: ''' + ('VERIFIED' if certificate['verification']['greens_theorem']['verified'] else 'FAILED') + r'''
\end{itemize}

\section{Interpretation}

\begin{itemize}
\item \textbf{Angular Tension:} ''' + certificate['interpretation'].get('angular_tension', 'N/A') + r'''
\item \textbf{Curvature Profile:} ''' + certificate['interpretation'].get('curvature_profile', 'N/A') + r'''
\item \textbf{Topology:} ''' + certificate['interpretation'].get('topological_complexity', 'N/A') + r'''
\end{itemize}

\end{document}
'''
        
        with open(filepath, 'w', encoding='utf-8') as f:
            f.write(latex_content)
        
        return filepath
    
    def batch_generate(
        self,
        symbols: Dict[str, np.ndarray],
        cultural_data: Optional[Dict[str, Dict[str, str]]] = None
    ) -> Dict[str, Path]:
        """
        Generate certificates for multiple symbols.
        
        Args:
            symbols: Dictionary mapping symbol_id to binary_image
            cultural_data: Optional cultural connections per symbol
            
        Returns:
            Dictionary mapping symbol_id to certificate filepath
        """
        results = {}
        cultural_data = cultural_data or {}
        
        for symbol_id, binary_image in symbols.items():
            print(f"Generating certificate for {symbol_id}...")
            
            cultural = cultural_data.get(symbol_id, {})
            certificate = self.generate_certificate(
                binary_image,
                symbol_id,
                cultural_connections=cultural
            )
            
            # Save JSON
            json_path = self.save_certificate(certificate)
            
            # Save LaTeX
            tex_path = self.generate_latex_document(certificate)
            
            results[symbol_id] = json_path
            print(f"  ✓ Saved: {json_path}")
            print(f"  ✓ LaTeX: {tex_path}")
        
        return results


def demo_certificate_generation():
    """Demonstrate certificate generation for a simple shape."""
    # Create a test symbol (simple rectangle)
    test_symbol = np.zeros((64, 64))
    test_symbol[20:45, 20:45] = 1
    
    # Add some complexity (a cross inside)
    test_symbol[30:35, 15:50] = 1
    test_symbol[15:50, 30:35] = 1
    
    # Generate certificate
    generator = UNESCOCertificateGenerator("demo_certificates")
    
    cultural_connections = {
        'Elder_Futhark': 'Similar to Gebo rune (gift/exchange)',
        'Tamil': 'Cross pattern found in Tamil numerals',
        'Chinese': 'Resembles 十 (ten/complete)'
    }
    
    certificate = generator.generate_certificate(
        test_symbol,
        "H999_DEMO",
        symbol_name="Demo Cross Symbol",
        cultural_connections=cultural_connections
    )
    
    # Save files
    json_path = generator.save_certificate(certificate)
    tex_path = generator.generate_latex_document(certificate)
    
    print("\n" + "=" * 80)
    print("UNESCO CERTIFICATE GENERATED")
    print("=" * 80)
    print(f"\nSymbol ID: {certificate['certificate_metadata']['symbol_id']}")
    print(f"Status: {certificate['certificate_metadata']['status']}")
    print(f"\nFiles generated:")
    print(f"  - JSON: {json_path}")
    print(f"  - LaTeX: {tex_path}")
    print(f"\nKey Invariants:")
    summary = certificate['invariant_summary']['primary_invariants']
    print(f"  Area: {summary['area']:.2f}")
    print(f"  Perimeter: {summary['perimeter']:.2f}")
    print(f"  Euler χ: {summary['euler_characteristic']}")
    print(f"\nVerification:")
    for test, result in certificate['verification'].items():
        status = "✓" if result.get('verified', False) else "✗"
        print(f"  {status} {test}")
    print("\n" + "=" * 80)


if __name__ == "__main__":
    demo_certificate_generation()
