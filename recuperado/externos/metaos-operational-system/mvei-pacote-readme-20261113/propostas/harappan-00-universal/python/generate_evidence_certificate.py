#!/usr/bin/env python3
"""
Generate Evidence Machine Mathematical Certificates
===================================================

Command-line tool to generate UNESCO-compatible mathematical certificates
for Harappan symbol sequences, demonstrating the Evidence Machine analysis.

This tool proves to UNESCO that the Harappan system is a complete field
equation system where symbol order affects the resulting indetermination
constant (I).

Usage:
    python python/generate_evidence_certificate.py --sequence GRID GRID X BARS_3
    python python/generate_evidence_certificate.py --all
    python python/generate_evidence_certificate.py --examples

Author: Harappan Universal System
Date: 2025-12-23
Version: 1.0.0
"""

import argparse
import sys
from pathlib import Path
from typing import List, Dict, Any

from mathematical_certificate import CertificateGenerator


# Predefined example sequences from the problem statement
EXAMPLE_SEQUENCES = {
    'SEQ_001_GRID_X_BARS': {
        'symbols': ['GRID', 'GRID', 'X', 'BARS_3'],
        'description': 'Two grids establish base (S=18, E=48), X operator applies exchange, three bars show residual I=3',
        'image_ref': 'image_1ae804.png (mentioned in problem statement)'
    },
    'SEQ_002_GRID_FISH': {
        'symbols': ['GRID', 'GRID', 'FISH'],
        'description': 'Two grids with Fish flow operator - transition from discrete to continuous',
        'image_ref': 'image_1ae83d.png (mentioned in problem statement)'
    },
    'SEQ_003_GRID_JAR': {
        'symbols': ['GRID', 'GRID', 'JAR'],
        'description': 'Two grids with Jar/V container operator - defining destination of flow',
        'image_ref': 'image_1ae862.png (mentioned in problem statement)'
    },
}


def generate_certificate_for_sequence(
    generator: CertificateGenerator,
    sequence: List[str],
    sequence_id: str,
    description: str = "",
    output_dir: Path = Path('output/certificates')
) -> Path:
    """
    Generate and save a certificate for a sequence.
    
    Args:
        generator: CertificateGenerator instance
        sequence: List of symbol identifiers
        sequence_id: Unique identifier
        description: Human-readable description
        output_dir: Output directory for certificates
        
    Returns:
        Path to saved certificate file
    """
    print(f"Generating certificate: {sequence_id}")
    print(f"  Sequence: {' → '.join(sequence)}")
    
    # Generate certificate
    certificate = generator.generate(
        sequence=sequence,
        sequence_id=sequence_id,
        description=description
    )
    
    # Save to file
    output_file = output_dir / f'{sequence_id}.json'
    certificate.save(output_file)
    
    # Display summary
    print(f"  ✓ S_accumulated: {certificate.sequence_analysis.S_accumulated}")
    print(f"  ✓ E_accumulated: {certificate.sequence_analysis.E_accumulated}")
    print(f"  ✓ I_final: {certificate.sequence_analysis.I_final}")
    print(f"  ✓ Saved to: {output_file}")
    print()
    
    return output_file


def generate_all_examples(output_dir: Path = Path('output/certificates')):
    """Generate certificates for all example sequences."""
    generator = CertificateGenerator()
    
    print("=" * 80)
    print("GENERATING EVIDENCE MACHINE CERTIFICATES")
    print("Gerando Certidões Matemáticas da Máquina de Evidências")
    print("=" * 80)
    print()
    
    output_files = []
    
    for sequence_id, info in EXAMPLE_SEQUENCES.items():
        output_file = generate_certificate_for_sequence(
            generator=generator,
            sequence=info['symbols'],
            sequence_id=sequence_id,
            description=info['description'],
            output_dir=output_dir
        )
        output_files.append(output_file)
    
    print("=" * 80)
    print(f"✓ Generated {len(output_files)} certificates")
    print(f"✓ Output directory: {output_dir}")
    print("=" * 80)
    print()
    
    return output_files


def list_examples():
    """List all available example sequences."""
    print("=" * 80)
    print("AVAILABLE EXAMPLE SEQUENCES")
    print("=" * 80)
    print()
    
    for sequence_id, info in EXAMPLE_SEQUENCES.items():
        print(f"{sequence_id}:")
        print(f"  Symbols: {' → '.join(info['symbols'])}")
        print(f"  Description: {info['description']}")
        print(f"  Image Reference: {info['image_ref']}")
        print()


def generate_custom_sequence(
    symbols: List[str],
    sequence_id: str,
    description: str = "",
    output_dir: Path = Path('output/certificates')
):
    """Generate certificate for a custom sequence."""
    generator = CertificateGenerator()
    
    print("=" * 80)
    print("GENERATING CUSTOM SEQUENCE CERTIFICATE")
    print("=" * 80)
    print()
    
    if not description:
        description = f"Custom sequence analysis: {' → '.join(symbols)}"
    
    output_file = generate_certificate_for_sequence(
        generator=generator,
        sequence=symbols,
        sequence_id=sequence_id,
        description=description,
        output_dir=output_dir
    )
    
    print("=" * 80)
    print("✓ Certificate generated successfully")
    print("=" * 80)
    print()
    
    return output_file


def main():
    """Main entry point."""
    parser = argparse.ArgumentParser(
        description='Generate Evidence Machine Mathematical Certificates',
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog='''
Examples:
  # Generate all example sequences
  python python/generate_evidence_certificate.py --all
  
  # List available examples
  python python/generate_evidence_certificate.py --examples
  
  # Generate custom sequence
  python python/generate_evidence_certificate.py --sequence GRID GRID X BARS_3 --id SEQ_CUSTOM
  
  # Generate with description
  python python/generate_evidence_certificate.py --sequence GRID FISH --id SEQ_FLOW --desc "Flow analysis"
        '''
    )
    
    parser.add_argument(
        '--all',
        action='store_true',
        help='Generate certificates for all example sequences'
    )
    
    parser.add_argument(
        '--examples',
        action='store_true',
        help='List all available example sequences'
    )
    
    parser.add_argument(
        '--sequence',
        nargs='+',
        help='Symbol sequence to analyze (space-separated)'
    )
    
    parser.add_argument(
        '--id',
        dest='sequence_id',
        help='Sequence identifier (required with --sequence)'
    )
    
    parser.add_argument(
        '--desc',
        dest='description',
        default='',
        help='Description of the sequence'
    )
    
    parser.add_argument(
        '--output',
        type=Path,
        default=Path('output/certificates'),
        help='Output directory for certificates (default: output/certificates)'
    )
    
    args = parser.parse_args()
    
    # Handle commands
    if args.examples:
        list_examples()
        return 0
    
    if args.all:
        generate_all_examples(args.output)
        return 0
    
    if args.sequence:
        if not args.sequence_id:
            print("ERROR: --id is required when using --sequence")
            print("Use --help for usage information")
            return 1
        
        generate_custom_sequence(
            symbols=args.sequence,
            sequence_id=args.sequence_id,
            description=args.description,
            output_dir=args.output
        )
        return 0
    
    # No command specified
    print("ERROR: No command specified")
    print("Use --help for usage information")
    print()
    print("Quick start:")
    print("  python python/generate_evidence_certificate.py --all")
    print("  python python/generate_evidence_certificate.py --examples")
    return 1


if __name__ == "__main__":
    sys.exit(main())
