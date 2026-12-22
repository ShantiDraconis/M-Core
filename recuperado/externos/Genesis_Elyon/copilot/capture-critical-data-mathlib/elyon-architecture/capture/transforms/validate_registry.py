#!/usr/bin/env python3
"""
Validate registry files against JSON schemas.

This script validates all registry JSON files against their corresponding
schemas to ensure data integrity and compliance with the capture layer
specifications.
"""

import json
import sys
from pathlib import Path
from typing import Dict, Any, List, Tuple
import jsonschema


def load_schema(schema_path: Path) -> Dict[str, Any]:
    """Load a JSON schema from file."""
    with open(schema_path, "r") as f:
        return json.load(f)


def load_registry(registry_path: Path) -> Dict[str, Any]:
    """Load a registry JSON file."""
    with open(registry_path, "r") as f:
        return json.load(f)


def validate_registry(
    registry_path: Path,
    schema_path: Path
) -> Tuple[bool, List[str]]:
    """
    Validate a registry file against its schema.
    
    Args:
        registry_path: Path to registry JSON file
        schema_path: Path to JSON schema file
        
    Returns:
        Tuple of (is_valid, error_messages)
    """
    errors = []
    
    try:
        registry = load_registry(registry_path)
        schema = load_schema(schema_path)
        
        # Validate against schema
        jsonschema.validate(instance=registry, schema=schema)
        
        return True, []
        
    except FileNotFoundError as e:
        errors.append(f"File not found: {e.filename}")
        return False, errors
    
    except json.JSONDecodeError as e:
        errors.append(f"Invalid JSON in {registry_path}: {e}")
        return False, errors
    
    except jsonschema.exceptions.ValidationError as e:
        errors.append(f"Schema validation failed: {e.message}")
        errors.append(f"  Path: {' -> '.join(str(p) for p in e.path)}")
        return False, errors
    
    except Exception as e:
        errors.append(f"Unexpected error: {e}")
        return False, errors


def validate_all_registries() -> int:
    """
    Validate all registry files.
    
    Returns:
        Exit code (0 for success, 1 for failure)
    """
    base_path = Path(__file__).parent.parent
    registry_path = base_path / "registry"
    schema_path = base_path.parent / "specs" / "data" / "schemas"
    
    # Define registry-schema pairs
    validations = [
        ("clay_problems.json", "clay.schema.json"),
        ("zenodo.json", "bibliometa.schema.json"),
        ("arxiv.json", "bibliometa.schema.json"),
        ("repos.json", "repos.schema.json"),
        ("internal_catalog.json", "repos.schema.json"),
    ]
    
    all_valid = True
    
    for registry_file, schema_file in validations:
        print(f"Validating {registry_file}...", end=" ")
        
        is_valid, errors = validate_registry(
            registry_path / registry_file,
            schema_path / schema_file
        )
        
        if is_valid:
            print("✓ PASS")
        else:
            print("✗ FAIL")
            for error in errors:
                print(f"  {error}")
            all_valid = False
    
    if all_valid:
        print("\n✓ All registries valid")
        return 0
    else:
        print("\n✗ Some registries failed validation")
        return 1


def main():
    """Main entry point for registry validation."""
    return validate_all_registries()


if __name__ == "__main__":
    sys.exit(main())
