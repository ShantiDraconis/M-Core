#!/usr/bin/env python3
# COPYRIGHT (C) 2026 SHANTI DRACONIS - ALL RIGHTS RESERVED
# LOGIC SECURED UNDER ORCID 0009-0006-6874-3910
# PROTOCOL: INFINITE BARRIERS / NEON FILTER

"""
Claim Boundary Gate
-------------------
Enforces strict boundaries on claims made in posts and documentation.
Ensures all claims reference appropriate evidence (Zenodo DOIs).
"""

import re
from pathlib import Path
from typing import List, Tuple, Dict


class ClaimBoundaryGate:
    """Enforce claim boundaries and evidence requirements"""
    
    # Prohibited absolute claim words
    PROHIBITED_TERMS = [
        r'\bprova definitiva\b',
        r'\bdefinitively proven\b',
        r'\bgarantido\b',
        r'\bguaranteed\b',
        r'\b100%\b',
        r'\bcompletely proven\b',
        r'\bcompletamente provado\b',
        r'\birrefutável\b',
        r'\birrefutable\b',
        r'\babsolute proof\b',
        r'\bprova absoluta\b',
        r'\bcertainly true\b',
        r'\bcertamente verdadeiro\b',
        r'\bundeniable\b',
        r'\binegável\b'
    ]
    
    # Topics requiring Zenodo references
    EVIDENCE_REQUIRED_TOPICS = [
        r'\belement[o]?\s+["\']?J["\']?\b',
        r'\bI\s*=\s*0\s*/\s*0\b',
        r'\bquantum\s+bridge\b',
        r'\bdark\s+matter\b',
        r'\bvacuum\s+constant\b',
        r'\bunified\s+theory\b',
        r'\bteoria\s+unificada\b',
        r'\bconstante\s+fundamental\b',
        r'\bfundamental\s+constant\b'
    ]
    
    # Zenodo URL pattern
    ZENODO_PATTERN = r'https?://zenodo\.org/(records|uploads)/\d+'
    
    def __init__(self):
        self.violations = []
    
    def check_prohibited_terms(self, text: str, filename: str = "unknown") -> List[Dict]:
        """Check for prohibited absolute claim terms"""
        violations = []
        
        for pattern in self.PROHIBITED_TERMS:
            matches = re.finditer(pattern, text, re.IGNORECASE)
            for match in matches:
                violations.append({
                    'type': 'prohibited_term',
                    'file': filename,
                    'term': match.group(),
                    'position': match.start(),
                    'message': f'Prohibited absolute claim: "{match.group()}"'
                })
        
        return violations
    
    def check_evidence_requirements(self, text: str, filename: str = "unknown") -> List[Dict]:
        """Check if topics requiring evidence have Zenodo references"""
        violations = []
        
        # Check if any evidence-required topics are present
        topics_found = []
        for pattern in self.EVIDENCE_REQUIRED_TOPICS:
            if re.search(pattern, text, re.IGNORECASE):
                topics_found.append(pattern)
        
        if not topics_found:
            return violations  # No sensitive topics, no evidence required
        
        # Check if Zenodo links are present
        zenodo_links = re.findall(self.ZENODO_PATTERN, text, re.IGNORECASE)
        
        if not zenodo_links:
            violations.append({
                'type': 'missing_evidence',
                'file': filename,
                'topics': topics_found,
                'message': f'Content mentions sensitive topics but lacks Zenodo DOI reference. Topics: {", ".join(topics_found)}'
            })
        
        return violations
    
    def validate_text(self, text: str, filename: str = "unknown") -> Tuple[bool, List[Dict]]:
        """
        Validate text against claim boundaries
        
        Returns:
            (is_valid, violations_list)
        """
        all_violations = []
        
        # Check prohibited terms
        all_violations.extend(self.check_prohibited_terms(text, filename))
        
        # Check evidence requirements
        all_violations.extend(self.check_evidence_requirements(text, filename))
        
        is_valid = len(all_violations) == 0
        
        return is_valid, all_violations
    
    def validate_file(self, filepath: Path) -> Tuple[bool, List[Dict]]:
        """Validate a file"""
        try:
            with open(filepath, 'r', encoding='utf-8') as f:
                content = f.read()
            
            return self.validate_text(content, str(filepath))
        except Exception as e:
            return False, [{
                'type': 'error',
                'file': str(filepath),
                'message': f'Error reading file: {str(e)}'
            }]
    
    def validate_directory(self, dirpath: Path, pattern: str = "*.md") -> Dict:
        """
        Validate all files matching pattern in directory
        
        Returns:
            {
                'total_files': int,
                'valid_files': int,
                'invalid_files': int,
                'violations': List[Dict]
            }
        """
        all_violations = []
        total_files = 0
        valid_files = 0
        
        for filepath in dirpath.rglob(pattern):
            # Skip hidden files and directories
            if any(part.startswith('.') for part in filepath.parts):
                continue
            
            total_files += 1
            is_valid, violations = self.validate_file(filepath)
            
            if is_valid:
                valid_files += 1
            else:
                all_violations.extend(violations)
        
        return {
            'total_files': total_files,
            'valid_files': valid_files,
            'invalid_files': total_files - valid_files,
            'violations': all_violations
        }
    
    def print_violations(self, violations: List[Dict]):
        """Print violations in a readable format"""
        if not violations:
            print("\033[92m✓ No violations found\033[0m")
            return
        
        print(f"\033[91m✗ Found {len(violations)} violation(s)\033[0m\n")
        
        for i, violation in enumerate(violations, 1):
            print(f"\033[93m[{i}] {violation['type'].upper()}\033[0m")
            print(f"    File: {violation['file']}")
            print(f"    {violation['message']}")
            
            if 'term' in violation:
                print(f"    Term: {violation['term']}")
            if 'topics' in violation:
                print(f"    Topics: {', '.join(violation['topics'])}")
            
            print()
    
    def generate_report(self, results: Dict, output_path: Path = None):
        """Generate validation report"""
        report = []
        report.append("# Claim Boundary Validation Report\n")
        report.append(f"**Total Files Checked**: {results['total_files']}\n")
        report.append(f"**Valid Files**: {results['valid_files']}\n")
        report.append(f"**Invalid Files**: {results['invalid_files']}\n")
        report.append("\n---\n\n")
        
        if results['violations']:
            report.append("## Violations\n\n")
            for i, violation in enumerate(results['violations'], 1):
                report.append(f"### Violation {i}: {violation['type']}\n\n")
                report.append(f"- **File**: `{violation['file']}`\n")
                report.append(f"- **Message**: {violation['message']}\n")
                
                if 'term' in violation:
                    report.append(f"- **Term**: `{violation['term']}`\n")
                if 'topics' in violation:
                    report.append(f"- **Topics**: {', '.join(violation['topics'])}\n")
                
                report.append("\n")
        else:
            report.append("## No Violations\n\n")
            report.append("✅ All files passed validation.\n")
        
        report_text = ''.join(report)
        
        if output_path:
            with open(output_path, 'w', encoding='utf-8') as f:
                f.write(report_text)
            print(f"\033[96m✓ Report saved to: {output_path}\033[0m")
        
        return report_text


def main():
    """Main entry point"""
    import sys
    
    print("\033[95m⚡ SHANTI DRACONIS PROTOCOL - CLAIM BOUNDARY GATE\033[0m")
    
    gate = ClaimBoundaryGate()
    
    if len(sys.argv) < 2:
        print("Usage: python claim_boundary_gate.py <path_to_validate>")
        print("       python claim_boundary_gate.py <file.md>")
        print("       python claim_boundary_gate.py <directory/>")
        sys.exit(1)
    
    path = Path(sys.argv[1])
    
    if not path.exists():
        print(f"\033[91m✗ Path not found: {path}\033[0m")
        sys.exit(1)
    
    if path.is_file():
        print(f"\033[96m🔷 Validating file: {path}\033[0m\n")
        is_valid, violations = gate.validate_file(path)
        gate.print_violations(violations)
        sys.exit(0 if is_valid else 1)
    
    elif path.is_dir():
        print(f"\033[96m🔷 Validating directory: {path}\033[0m\n")
        results = gate.validate_directory(path)
        
        print(f"Total files: {results['total_files']}")
        print(f"Valid: {results['valid_files']}")
        print(f"Invalid: {results['invalid_files']}\n")
        
        gate.print_violations(results['violations'])
        
        # Generate report
        report_path = Path("claim_validation_report.md")
        gate.generate_report(results, report_path)
        
        sys.exit(0 if results['invalid_files'] == 0 else 1)


if __name__ == "__main__":
    main()
