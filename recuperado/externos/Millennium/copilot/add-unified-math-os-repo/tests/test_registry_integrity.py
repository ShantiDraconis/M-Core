"""
Test Registry Integrity

Ensures consistency of meta/registry/*.yml files
"""

import yaml
from pathlib import Path

def test_problems_registry():
    """Test problems registry is valid YAML"""
    registry_path = Path(__file__).parent.parent / 'meta' / 'registry' / 'problems.yml'
    with open(registry_path) as f:
        data = yaml.safe_load(f)
    assert 'problems' in data
    assert len(data['problems']) == 7

def test_operators_registry():
    """Test operators registry is valid"""
    registry_path = Path(__file__).parent.parent / 'meta' / 'registry' / 'operators.yml'
    with open(registry_path) as f:
        data = yaml.safe_load(f)
    assert 'operators' in data
    assert len(data['operators']) >= 7  # +, -, ×, ÷, =, I, Δ

if __name__ == '__main__':
    test_problems_registry()
    print("✓ Problems registry")
    
    test_operators_registry()
    print("✓ Operators registry")
    
    print("\nRegistry integrity tests passed!")
