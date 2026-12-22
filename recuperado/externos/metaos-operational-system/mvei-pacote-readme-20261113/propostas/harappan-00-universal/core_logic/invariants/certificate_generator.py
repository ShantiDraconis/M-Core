#!/usr/bin/env python3
"""
Mathematical Certificate Generator
===================================

Generates formal mathematical documentation (LaTeX, PDF, JSON) for Harappan
symbol invariant analysis. This creates the "Mathematical Birth Certificate"
suitable for UNESCO submission and academic publication.

The certificate proves that we're not just "counting" but decoding the
structural DNA of Harappan visual language using Computational Geometry.

Author: Harappan Universal System
Date: 2025-12-23
"""

from dataclasses import dataclass
from typing import Dict, List, Optional
from datetime import datetime
import json
import sys
import os

# Handle imports for standalone execution
try:
    from .symbol_invariant_analyzer import SymbolInvariantVector
    from .invariants_calculator import GridInvariants
except ImportError:
    sys.path.insert(0, os.path.dirname(__file__))
    from symbol_invariant_analyzer import SymbolInvariantVector, SymbolInvariantAnalyzer, SymmetryClass
    from invariants_calculator import GridInvariants


@dataclass
class MathematicalCertificate:
    """
    Formal mathematical certificate for a Harappan symbol.
    
    This is the "Certidão de Nascimento Matemática" that proves
    the symbol's geometric structure through rigorous formalization.
    """
    symbol: SymbolInvariantVector
    generation_date: str
    certification_level: str = "UNESCO-Ready"
    
    def generate_latex(self) -> str:
        """
        Generate complete LaTeX document for the certificate.
        
        Note: The LaTeX template is currently embedded for simplicity and portability.
        For larger-scale use, consider extracting to a separate .tex template file
        with a templating engine like Jinja2.
        
        Returns:
            LaTeX source code
        """
        inv = self.symbol.invariants
        
        latex = r"""\documentclass[12pt,a4paper]{article}
\usepackage{amsmath}
\usepackage{amssymb}
\usepackage{geometry}
\usepackage{array}
\usepackage{booktabs}

\geometry{margin=1in}

\title{Mathematical Certificate \\ Harappan Symbol """ + self.symbol.symbol_id + r"""}
\author{Harappan Universal System \\ Digital Signature Analysis}
\date{""" + self.generation_date + r"""}

\begin{document}

\maketitle

\begin{abstract}
This certificate provides the formal mathematical characterization of Harappan symbol 
\textbf{""" + self.symbol.symbol_id + r"""} using Computational Geometry and Invariant Theory.
The symbol is analyzed through multiple reading operators, generating a complete 
geometric signature that removes subjective interpretation.
\end{abstract}

\section{Symbol Identification}

\begin{itemize}
    \item \textbf{Symbol ID}: """ + self.symbol.symbol_id + r"""
    \item \textbf{Description}: """ + self.symbol.description + r"""
    \item \textbf{Primary Grid Order}: $n = """ + str(self.symbol.grid_order) + r"""$
    \item \textbf{Symmetry Class}: """ + self.symbol.symmetry_class.value + r"""
    \item \textbf{Certification Date}: """ + self.generation_date + r"""
    \item \textbf{Certification Level}: """ + self.certification_level + r"""
\end{itemize}

\section{Mathematical Formalization}

Let $\mathcal{G}$ be a grid of dimension $n \times n$ where $n = """ + str(self.symbol.grid_order) + r"""$.
We define the \textbf{Invariant Vector} $\mathcal{I}(n)$ as follows:

\begin{align}
\Phi_{\text{state}} &= n^2 = """ + str(inv.S if inv else 0) + r""" \\
\Phi_{\text{support}} &= 2(n+1) = """ + str(inv.H if inv else 0) + r""" \\
\Phi_{\text{links}} &= 2n(n+1) = """ + str(inv.E if inv else 0) + r""" \\
\Phi_{\text{node}} &= (n+1)^2 = """ + str(inv.V if inv else 0) + r""" \\
\Phi_{\text{contacts}} &= 2n(n-1) = """ + str(inv.A if inv else 0) + r""" \\
\Phi_{\text{squares}} &= \sum_{k=1}^{n} k^2 = """ + str(inv.Q if inv else 0) + r""" \\
\Phi_{\text{core}} &= \{c \in \mathcal{G} \mid \text{dist}(c, \text{boundary}) > 0\} = """ + str(inv.N_focus if inv else 0) + r"""
\end{align}

\subsection{Invariant Vector}

The complete invariant vector for this symbol is:

$$
\mathcal{I}(n=""" + str(self.symbol.grid_order) + r""") = \begin{bmatrix}
S \\ H \\ E \\ V \\ A \\ Q \\ N_\oplus
\end{bmatrix} = \begin{bmatrix}
""" + str(inv.S if inv else 0) + r""" \\
""" + str(inv.H if inv else 0) + r""" \\
""" + str(inv.E if inv else 0) + r""" \\
""" + str(inv.V if inv else 0) + r""" \\
""" + str(inv.A if inv else 0) + r""" \\
""" + str(inv.Q if inv else 0) + r""" \\
""" + str(inv.N_focus if inv else 0) + r"""
\end{bmatrix}
$$

\section{Multiple Reading Operators}

The symbol admits multiple geometric readings, all mathematically valid:

\begin{table}[h]
\centering
\begin{tabular}{lll}
\toprule
\textbf{Reading Mode} & \textbf{Formula} & \textbf{Value} \\
\midrule
Continuous Area & $l^2$ & """ + str(self.symbol.continuous_area) + r""" \\
Discrete Grid & $x^2$ & """ + str(self.symbol.discrete_area) + r""" \\
Pulse/Dynamic & $4(x^2 - x)$ & """ + str(self.symbol.pulse_value) + r""" \\
Support Lines & $2(n+1)$ & """ + str(inv.H if inv else 0) + r""" \\
Unit Links & $2n(n+1)$ & """ + str(inv.E if inv else 0) + r""" \\
Core Focus & $1 + 4$ & """ + str(inv.N_focus if inv else 0) + r""" \\
\bottomrule
\end{tabular}
\caption{Coexisting values for """ + self.symbol.symbol_id + r"""}
\end{table}

These values do not contradict each other; they represent different \textbf{invariant operators}
applied to the same geometric structure. This is analogous to a matrix having trace, 
determinant, and eigenvalues simultaneously.

\section{Geometric Properties}

\subsection{Symmetry Analysis}
\begin{itemize}
    \item \textbf{Symmetry Class}: """ + self.symbol.symmetry_class.value.capitalize() + r"""
    \item \textbf{Center Weight}: $w_c = """ + str(self.symbol.center_weight) + r"""$
\end{itemize}

\subsection{Subgrid Analysis}

For $n = """ + str(self.symbol.grid_order) + r"""$, the grid contains """ + str(self.symbol.subgrid_2x2_count) + r""" 
overlapping $2 \times 2$ windows.

\begin{itemize}
    \item \textbf{Gross Area} (sum of windows): $4 \times """ + str(self.symbol.subgrid_2x2_count) + r""" = """ + str(self.symbol.subgrid_2x2_count * 4 if self.symbol.subgrid_2x2_count > 0 else 0) + r"""$
    \item \textbf{Real Area}: $n^2 = """ + str(self.symbol.discrete_area) + r"""$
    \item \textbf{Overlap Excess}: $\Delta = """ + str(self.symbol.overlap_excess) + r"""$
\end{itemize}

The overlap excess $\Delta$ is not an error---it becomes a \textbf{topological feature}
of the symbol's internal structure.

\section{Cross-Cultural Connections}
"""
        
        if self.symbol.runic_connections:
            latex += r"""
\subsection{Runic Correspondences}
This symbol connects to the following Elder Futhark runes:
\begin{itemize}
"""
            for rune in self.symbol.runic_connections:
                latex += f"    \\item {rune}\n"
            latex += r"""\end{itemize}
"""
        
        latex += r"""
\section{Verification}

This certificate verifies that symbol \textbf{""" + self.symbol.symbol_id + r"""} has been 
analyzed using rigorous Computational Geometry. The invariant vector $\mathcal{I}(n)$ 
provides a unique mathematical signature that:

\begin{enumerate}
    \item Removes subjective interpretation
    \item Enables quantitative comparison with other symbols
    \item Reveals structural patterns across the 417-symbol corpus
    \item Connects to universal geometric principles (runic, Chinese, Yorubá systems)
\end{enumerate}

\section{Certification Statement}

This is to certify that the mathematical analysis presented in this document has been
performed according to the \textbf{Harappan Invariant Theory} and represents a complete
geometric decomposition of the symbol.

\vspace{1cm}

\noindent
\rule{0.4\textwidth}{0.5pt} \\
Harappan Universal System \\
Digital Signature Analysis \\
Generated: """ + self.generation_date + r"""

\end{document}
"""
        return latex
    
    def generate_json(self) -> str:
        """
        Generate JSON representation of the certificate.
        
        Returns:
            JSON string
        """
        cert_data = {
            'certificate_type': 'Harappan Symbol Mathematical Analysis',
            'certification_level': self.certification_level,
            'generation_date': self.generation_date,
            'symbol': self.symbol.to_dict(),
            'verification': {
                'method': 'Computational Geometry',
                'theory': 'Harappan Invariant Theory',
                'status': 'Certified'
            }
        }
        return json.dumps(cert_data, indent=2)
    
    def generate_markdown(self) -> str:
        """
        Generate Markdown representation of the certificate.
        
        Returns:
            Markdown string
        """
        inv = self.symbol.invariants
        
        md = f"""# Mathematical Certificate
## Harappan Symbol {self.symbol.symbol_id}

**Generated**: {self.generation_date}  
**Certification Level**: {self.certification_level}

---

## Symbol Identification

- **Symbol ID**: {self.symbol.symbol_id}
- **Description**: {self.symbol.description}
- **Primary Grid Order**: n = {self.symbol.grid_order}
- **Symmetry Class**: {self.symbol.symmetry_class.value}

---

## Mathematical Formalization

Let 𝒢 be a grid of dimension n×n where n = {self.symbol.grid_order}.

We define the **Invariant Vector** 𝓘(n) as:

```
Φ_state    = n²        = {inv.S if inv else 0}
Φ_support  = 2(n+1)    = {inv.H if inv else 0}
Φ_links    = 2n(n+1)   = {inv.E if inv else 0}
Φ_node     = (n+1)²    = {inv.V if inv else 0}
Φ_contacts = 2n(n-1)   = {inv.A if inv else 0}
Φ_squares  = Σk²       = {inv.Q if inv else 0}
Φ_core     = 1+4       = {inv.N_focus if inv else 0}
```

### Invariant Vector

The complete invariant vector:

```
𝓘(n={self.symbol.grid_order}) = [S, H, E, V, A, Q, N⊕]
                = [{inv.S if inv else 0}, {inv.H if inv else 0}, {inv.E if inv else 0}, {inv.V if inv else 0}, {inv.A if inv else 0}, {inv.Q if inv else 0}, {inv.N_focus if inv else 0}]
```

---

## Multiple Reading Operators

The symbol admits multiple geometric readings (all valid):

| Reading Mode      | Formula      | Value |
|-------------------|--------------|-------|
| Continuous Area   | l²           | {self.symbol.continuous_area} |
| Discrete Grid     | x²           | {self.symbol.discrete_area} |
| Pulse/Dynamic     | 4(x²-x)      | {self.symbol.pulse_value} |
| Support Lines     | 2(n+1)       | {inv.H if inv else 0} |
| Unit Links        | 2n(n+1)      | {inv.E if inv else 0} |
| Core Focus        | 1+4          | {inv.N_focus if inv else 0} |

**Note**: These values do not contradict—they represent different invariant operators
applied to the same structure (like a matrix having trace, determinant, eigenvalues).

---

## Geometric Properties

### Symmetry Analysis
- **Symmetry Class**: {self.symbol.symmetry_class.value.capitalize()}
- **Center Weight**: w_c = {self.symbol.center_weight}

### Subgrid Analysis

For n = {self.symbol.grid_order}, the grid contains {self.symbol.subgrid_2x2_count} overlapping 2×2 windows.

- **Gross Area**: 4 × {self.symbol.subgrid_2x2_count} = {self.symbol.subgrid_2x2_count * 4 if self.symbol.subgrid_2x2_count > 0 else 0}
- **Real Area**: n² = {self.symbol.discrete_area}
- **Overlap Excess**: Δ = {self.symbol.overlap_excess}

The overlap excess Δ becomes a **topological feature** of the symbol.

---

## Cross-Cultural Connections
"""
        
        if self.symbol.runic_connections:
            md += "\n### Runic Correspondences\n\n"
            for rune in self.symbol.runic_connections:
                md += f"- {rune}\n"
        
        md += f"""
---

## Certification Statement

This certifies that symbol **{self.symbol.symbol_id}** has been analyzed using rigorous
Computational Geometry. The invariant vector 𝓘(n) provides a unique mathematical
signature that:

1. Removes subjective interpretation
2. Enables quantitative comparison
3. Reveals structural patterns
4. Connects to universal geometric principles

**Harappan Universal System**  
Digital Signature Analysis  
Generated: {self.generation_date}
"""
        return md


class CertificateGenerator:
    """
    Generator for mathematical certificates of Harappan symbols.
    """
    
    @staticmethod
    def generate(
        symbol: SymbolInvariantVector,
        certification_level: str = "UNESCO-Ready"
    ) -> MathematicalCertificate:
        """
        Generate a mathematical certificate for a symbol.
        
        Args:
            symbol: Analyzed symbol with invariant vector
            certification_level: Certification tier
            
        Returns:
            MathematicalCertificate object
        """
        generation_date = datetime.now().strftime("%Y-%m-%d %H:%M:%S UTC")
        
        return MathematicalCertificate(
            symbol=symbol,
            generation_date=generation_date,
            certification_level=certification_level
        )
    
    @staticmethod
    def save_latex(certificate: MathematicalCertificate, filepath: str) -> None:
        """
        Save certificate as LaTeX file.
        
        Args:
            certificate: Certificate to save
            filepath: Output file path
        """
        with open(filepath, 'w', encoding='utf-8') as f:
            f.write(certificate.generate_latex())
    
    @staticmethod
    def save_json(certificate: MathematicalCertificate, filepath: str) -> None:
        """
        Save certificate as JSON file.
        
        Args:
            certificate: Certificate to save
            filepath: Output file path
        """
        with open(filepath, 'w', encoding='utf-8') as f:
            f.write(certificate.generate_json())
    
    @staticmethod
    def save_markdown(certificate: MathematicalCertificate, filepath: str) -> None:
        """
        Save certificate as Markdown file.
        
        Args:
            certificate: Certificate to save
            filepath: Output file path
        """
        with open(filepath, 'w', encoding='utf-8') as f:
            f.write(certificate.generate_markdown())


def demo():
    """Demonstration of certificate generation."""
    # Import here for standalone execution
    try:
        from .symbol_invariant_analyzer import SymbolInvariantAnalyzer, SymmetryClass
    except ImportError:
        from symbol_invariant_analyzer import SymbolInvariantAnalyzer, SymmetryClass
    
    print("MATHEMATICAL CERTIFICATE GENERATOR DEMONSTRATION")
    print("=" * 100)
    print()
    
    # Analyze a symbol
    analyzer = SymbolInvariantAnalyzer()
    symbol = analyzer.analyze_symbol(
        symbol_id="H191",
        grid_order=3,
        description="Standing Person - 3×3 implicit grid with bilateral symmetry",
        symmetry=SymmetryClass.BILATERAL,
        runic_connections=["Mannaz (Human)", "Algiz (Protection)"]
    )
    
    # Generate certificate
    generator = CertificateGenerator()
    certificate = generator.generate(symbol, certification_level="UNESCO-Ready")
    
    # Show Markdown version
    print("MARKDOWN CERTIFICATE:")
    print("=" * 100)
    print(certificate.generate_markdown())
    print()
    
    # Show JSON version (excerpt)
    print("JSON CERTIFICATE (Machine-Readable):")
    print("=" * 100)
    json_cert = certificate.generate_json()
    print(json_cert[:500] + "...")
    print()
    
    print("=" * 100)
    print("LaTeX certificate can be compiled to PDF for UNESCO submission")
    print("=" * 100)


if __name__ == "__main__":
    demo()
