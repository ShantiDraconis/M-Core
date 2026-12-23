#!/usr/bin/env python3
"""
check-registry.py — Validate YAML registry files and cross-references

This script validates:
1. YAML syntax correctness
2. ID uniqueness across files
3. Cross-references between files
4. Mode consistency (no I=0/0 in classical modules)
5. Required fields presence

Usage:
    python scripts/check-registry.py [--strict] [--verbose]
"""

import argparse
import os
import re
import sys
from pathlib import Path
from typing import Any

# Try to import yaml, provide helpful error if not available
try:
    import yaml
except ImportError:
    print("Error: PyYAML is required. Install with: pip install pyyaml")
    sys.exit(1)


class RegistryValidator:
    """Validates the Universal registry files."""

    def __init__(self, base_path: Path, strict: bool = False, verbose: bool = False):
        self.base_path = base_path
        self.strict = strict
        self.verbose = verbose
        self.errors: list[str] = []
        self.warnings: list[str] = []
        self.data: dict[str, Any] = {}

    def log(self, msg: str) -> None:
        """Log verbose messages."""
        if self.verbose:
            print(f"  [INFO] {msg}")

    def error(self, msg: str) -> None:
        """Record an error."""
        self.errors.append(msg)
        print(f"  [ERROR] {msg}")

    def warn(self, msg: str) -> None:
        """Record a warning."""
        self.warnings.append(msg)
        if self.verbose:
            print(f"  [WARN] {msg}")

    def load_yaml(self, filename: str) -> dict[str, Any] | None:
        """Load and parse a YAML file."""
        filepath = self.base_path / filename
        if not filepath.exists():
            self.error(f"File not found: {filename}")
            return None

        try:
            with open(filepath, "r", encoding="utf-8") as f:
                data = yaml.safe_load(f)
            self.log(f"Loaded {filename}")
            return data
        except yaml.YAMLError as e:
            self.error(f"YAML syntax error in {filename}: {e}")
            return None

    def validate_problems(self) -> bool:
        """Validate problems.yml."""
        print("\nValidating registry/problems.yml...")
        data = self.load_yaml("registry/problems.yml")
        if not data:
            return False

        self.data["problems"] = data
        problems = data.get("problems", [])

        if not problems:
            self.error("No problems defined in problems.yml")
            return False

        problem_ids = set()
        for prob in problems:
            # Check required fields
            if "id" not in prob:
                self.error(f"Problem missing 'id': {prob}")
                continue

            pid = prob["id"]
            if pid in problem_ids:
                self.error(f"Duplicate problem ID: {pid}")
            problem_ids.add(pid)

            # Check required fields
            required = ["name", "description"]
            for field in required:
                if field not in prob:
                    self.warn(f"Problem {pid} missing field: {field}")

            self.log(f"Problem {pid}: OK")

        self.data["problem_ids"] = problem_ids
        return len(self.errors) == 0

    def validate_agents(self) -> bool:
        """Validate agents.yml."""
        print("\nValidating registry/agents.yml...")
        data = self.load_yaml("registry/agents.yml")
        if not data:
            return False

        self.data["agents"] = data
        agents = data.get("agents", [])

        if not agents:
            self.error("No agents defined in agents.yml")
            return False

        agent_ids = set()
        for agent in agents:
            if "id" not in agent:
                self.error(f"Agent missing 'id': {agent}")
                continue

            aid = agent["id"]
            if aid in agent_ids:
                self.error(f"Duplicate agent ID: {aid}")
            agent_ids.add(aid)

            # Check type
            if "type" not in agent:
                self.warn(f"Agent {aid} missing 'type' field")

            # Check mode_support
            if "mode_support" in agent:
                for mode in agent["mode_support"]:
                    if mode not in ["classical", "symbolic"]:
                        self.error(f"Agent {aid} has invalid mode: {mode}")

            # If problem type, check problem exists
            if agent.get("type") == "problem" and "problem" in agent:
                prob = agent["problem"]
                if "problem_ids" in self.data and prob not in self.data["problem_ids"]:
                    self.error(f"Agent {aid} references unknown problem: {prob}")

            self.log(f"Agent {aid}: OK")

        self.data["agent_ids"] = agent_ids
        return len(self.errors) == 0

    def validate_cross_review(self) -> bool:
        """Validate cross-review.yml."""
        print("\nValidating registry/cross-review.yml...")
        data = self.load_yaml("registry/cross-review.yml")
        if not data:
            return False

        self.data["cross_review"] = data
        reviews = data.get("cross_review", [])

        for review in reviews:
            source = review.get("source")
            if not source:
                self.error(f"Cross-review entry missing 'source': {review}")
                continue

            # Check source exists (either as problem or agent)
            if "problem_ids" in self.data and source not in self.data["problem_ids"]:
                if "agent_ids" in self.data and source not in self.data["agent_ids"]:
                    self.warn(f"Cross-review source not found: {source}")

            reviewers = review.get("reviewers", [])
            for rev in reviewers:
                target = rev.get("target")
                if target and "problem_ids" in self.data:
                    if target not in self.data["problem_ids"]:
                        self.warn(f"Cross-review target not found: {target}")

            self.log(f"Cross-review {source}: OK")

        return len(self.errors) == 0

    def validate_results(self) -> bool:
        """Validate results.yml."""
        print("\nValidating registry/results.yml...")
        data = self.load_yaml("registry/results.yml")
        if not data:
            return False

        self.data["results"] = data
        results = data.get("results", [])

        result_ids = set()
        for result in results:
            if "id" not in result:
                self.error(f"Result missing 'id': {result}")
                continue

            rid = result["id"]
            if rid in result_ids:
                self.error(f"Duplicate result ID: {rid}")
            result_ids.add(rid)

            # Check required fields
            required = ["problem", "mode", "title", "status"]
            for field in required:
                if field not in result:
                    self.warn(f"Result {rid} missing field: {field}")

            # Check problem exists
            prob = result.get("problem")
            if prob and "problem_ids" in self.data:
                if prob not in self.data["problem_ids"]:
                    self.error(f"Result {rid} references unknown problem: {prob}")

            # Check mode is valid
            mode = result.get("mode")
            if mode and mode not in ["classical", "symbolic", "hybrid"]:
                self.error(f"Result {rid} has invalid mode: {mode}")

            # Check status is valid
            status = result.get("status")
            valid_statuses = [
                "draft",
                "statement-only",
                "formalized",
                "proved",
                "checked",
            ]
            if status and status not in valid_statuses:
                self.warn(f"Result {rid} has unusual status: {status}")

            # Check reviewers exist
            reviewers = result.get("reviewers", [])
            for rev in reviewers:
                if "agent_ids" in self.data and rev not in self.data["agent_ids"]:
                    self.warn(f"Result {rid} has unknown reviewer: {rev}")

            self.log(f"Result {rid}: OK")

        self.data["result_ids"] = result_ids
        return len(self.errors) == 0

    def validate_mode_yml(self) -> bool:
        """Validate MODE.yml."""
        print("\nValidating MODE.yml...")
        data = self.load_yaml("MODE.yml")
        if not data:
            return False

        self.data["mode"] = data

        # Check required fields
        required = ["active_mode", "author_repo", "reviewer_repo"]
        for field in required:
            if field not in data:
                self.error(f"MODE.yml missing required field: {field}")

        # Check active_mode is valid
        mode = data.get("active_mode")
        valid_modes = ["classical-author", "symbolic-author", "review-only"]
        if mode and mode not in valid_modes:
            self.error(f"MODE.yml has invalid active_mode: {mode}")

        self.log("MODE.yml: OK")
        return len(self.errors) == 0

    def check_classical_symbolic_separation(self) -> bool:
        """Check that classical files don't use I=0/0 symbols."""
        print("\nChecking classical/symbolic separation...")

        # Patterns that indicate symbolic content
        symbolic_patterns = [
            r"\bI\s*=\s*0\s*/\s*0\b",  # I = 0/0
            r"\b0\s*/\s*0\b",  # 0/0
            r"\bSBFE\b",  # SBFE
            r"\bcollapse\s*I\b",  # collapse I
            r"\bsymbolic[_-]balance\b",  # symbolic_balance or symbolic-balance
        ]

        # Files to check (use itertools.chain to avoid memory-intensive list creation)
        from itertools import chain
        lean_files = (self.base_path / "lean4").rglob("*.lean")
        coq_files = (self.base_path / "coq").rglob("*.v")

        violations = []

        for filepath in chain(lean_files, coq_files):
            try:
                with open(filepath, "r", encoding="utf-8") as f:
                    content = f.read()

                # Check if file is marked as classical
                if "@mode classical" in content or "-- MODE: classical" in content:
                    for pattern in symbolic_patterns:
                        if re.search(pattern, content, re.IGNORECASE):
                            violations.append(f"{filepath}: Found symbolic content in classical module")
                            break
            except (IOError, UnicodeDecodeError) as e:
                self.warn(f"Could not read file: {filepath}: {e}")

        for v in violations:
            self.error(v)

        if not violations:
            self.log("Classical/symbolic separation: OK")

        return len(violations) == 0

    def validate_all(self) -> bool:
        """Run all validations."""
        print("=" * 60)
        print("Universal Registry Validator")
        print("=" * 60)

        success = True

        # Validate YAML files
        success = self.validate_problems() and success
        success = self.validate_agents() and success
        success = self.validate_cross_review() and success
        success = self.validate_results() and success
        success = self.validate_mode_yml() and success

        # Check mode separation
        success = self.check_classical_symbolic_separation() and success

        # Summary
        print("\n" + "=" * 60)
        print("VALIDATION SUMMARY")
        print("=" * 60)
        print(f"Errors:   {len(self.errors)}")
        print(f"Warnings: {len(self.warnings)}")

        if self.strict and self.warnings:
            print("\n[STRICT MODE] Treating warnings as errors")
            success = False

        if success:
            print("\n✓ All validations passed!")
        else:
            print("\n✗ Validation failed!")
            if self.errors:
                print("\nErrors:")
                for e in self.errors:
                    print(f"  - {e}")

        return success


def main() -> int:
    parser = argparse.ArgumentParser(description="Validate Universal registry files")
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Treat warnings as errors",
    )
    parser.add_argument(
        "--verbose",
        "-v",
        action="store_true",
        help="Verbose output",
    )
    parser.add_argument(
        "--path",
        type=str,
        default=".",
        help="Base path to repository (default: current directory)",
    )

    args = parser.parse_args()
    base_path = Path(args.path).resolve()

    if not (base_path / "AGENTS.md").exists():
        print(f"Error: Not a valid Universal repository: {base_path}")
        print("AGENTS.md not found")
        return 1

    validator = RegistryValidator(base_path, strict=args.strict, verbose=args.verbose)
    success = validator.validate_all()

    return 0 if success else 1


if __name__ == "__main__":
    sys.exit(main())
