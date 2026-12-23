#!/usr/bin/env python3
#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
═══════════════════════════════════════════════════════════════════════════════
COPYRIGHT NOTICE — PROPRIETARY AND CONFIDENTIAL
═══════════════════════════════════════════════════════════════════════════════

Project:    The 0/0 Unified Refutation: Millennium Problems Stabilization Protocol
Author:     Shanti Draconis / Tiago Paschoalatto Fagliari
Copyright:  © 2026 All Rights Reserved
ID:         LA2028-0/0-MAT-CLL
Protection: Berne Convention (Automatic International Copyright)

═══════════════════════════════════════════════════════════════════════════════
⚠️  LEGAL WARNING — READ BEFORE USE
═══════════════════════════════════════════════════════════════════════════════

This file is protected by international copyright law and trade secret law.

PROHIBITED WITHOUT WRITTEN AUTHORIZATION:
  ❌ Commercial use
  ❌ Reproduction or distribution
  ❌ Modification or derivative works
  ❌ Reverse engineering
  ❌ Use in production systems
  ❌ Appropriation of methods or algorithms

PERMITTED (with attribution):
  ✓ Academic study and research (non-commercial)
  ✓ Citation in scholarly works
  ✓ Personal educational use

═══════════════════════════════════════════════════════════════════════════════
🐉 SHANTI DRACONIS COMPLIANCE CLAUSE
═══════════════════════════════════════════════════════════════════════════════

This code incorporates PHASE-LOCKING PROTECTION:

⚠️  UNAUTHORIZED USE TRIGGERS:
    • Parameter divergence
    • Phase mismatch errors
    • Invalid mathematical results
    • Audit logging of violation attempts

🔒 CONSEQUENCES OF MISAPPROPRIATION:
    • Immediate system divergence
    • Legal action for IP violation
    • Damages calculated on project value (LA 2028)
    • Professional and academic consequences

📊 ALL ACCESS IS LOGGED AND MONITORED

═══════════════════════════════════════════════════════════════════════════════
ACCEPTANCE OF TERMS
═══════════════════════════════════════════════════════════════════════════════

By accessing, reading, or executing this file, you acknowledge and agree to:

1. The copyright holder's intellectual property rights
2. All restrictions stated in LICENSE and COPYRIGHT-NOTICE.md
3. The technical protection measures described in COMPLIANCE.md
4. That violations will result in legal and technical consequences

For licensing inquiries: See COPYRIGHT-NOTICE.md
For compliance details: See COMPLIANCE.md

═══════════════════════════════════════════════════════════════════════════════
POISON PILL NOTICE
═══════════════════════════════════════════════════════════════════════════════

"The 0/0 framework is self-protecting. Those who cooperate receive light.
Those who attempt misappropriation encounter the mathematical abyss."
                                                        — Shanti Draconis

═══════════════════════════════════════════════════════════════════════════════
"""

"""
check-registry.py — Universe-0-0 Registry Validator

Validates YAML files in the registry/ directory for:
- Valid YAML syntax
- ID consistency across files
- Required fields present
- Cross-references valid
"""

import sys
import os
import yaml
from pathlib import Path
from typing import Dict, List, Set, Any, Tuple

# Colors for terminal output
class Colors:
    RED = '\033[91m'
    GREEN = '\033[92m'
    YELLOW = '\033[93m'
    BLUE = '\033[94m'
    END = '\033[0m'

def print_ok(msg: str) -> None:
    print(f"{Colors.GREEN}✓{Colors.END} {msg}")

def print_warn(msg: str) -> None:
    print(f"{Colors.YELLOW}⚠{Colors.END} {msg}")

def print_error(msg: str) -> None:
    print(f"{Colors.RED}✗{Colors.END} {msg}")

def print_info(msg: str) -> None:
    print(f"{Colors.BLUE}ℹ{Colors.END} {msg}")

def load_yaml(path: Path) -> Tuple[Any, str]:
    """Load a YAML file and return (data, error_message)."""
    try:
        with open(path, 'r', encoding='utf-8') as f:
            data = yaml.safe_load(f)
        return data, ""
    except yaml.YAMLError as e:
        return None, f"YAML syntax error: {e}"
    except FileNotFoundError:
        return None, f"File not found: {path}"
    except Exception as e:
        return None, f"Error loading {path}: {e}"

def validate_problems(data: Dict, all_agents: Set[str]) -> List[str]:
    """Validate problems.yml structure."""
    errors = []
    
    if not data or 'problems' not in data:
        errors.append("Missing 'problems' key in problems.yml")
        return errors
    
    problem_ids: Set[str] = set()
    
    for i, problem in enumerate(data['problems']):
        # Check required fields
        if 'id' not in problem:
            errors.append(f"Problem {i+1}: missing 'id' field")
            continue
        
        pid = problem['id']
        
        # Check for duplicate IDs
        if pid in problem_ids:
            errors.append(f"Duplicate problem ID: {pid}")
        problem_ids.add(pid)
        
        # Check required fields
        required = ['name', 'description', 'category', 'status', 'primary_agent']
        for field in required:
            if field not in problem:
                errors.append(f"Problem {pid}: missing '{field}' field")
        
        # Check agent exists
        if 'primary_agent' in problem:
            agent = problem['primary_agent']
            if all_agents and agent not in all_agents:
                errors.append(f"Problem {pid}: primary_agent '{agent}' not found in agents.yml")
        
        # Check cross_reviewers
        if 'cross_reviewers' in problem:
            for reviewer in problem['cross_reviewers']:
                if all_agents and reviewer not in all_agents:
                    errors.append(f"Problem {pid}: cross_reviewer '{reviewer}' not found in agents.yml")
    
    return errors

def validate_agents(data: Dict) -> Tuple[List[str], Set[str]]:
    """Validate agents.yml structure and return (errors, agent_ids)."""
    errors = []
    agent_ids: Set[str] = set()
    
    if not data or 'agents' not in data:
        errors.append("Missing 'agents' key in agents.yml")
        return errors, agent_ids
    
    for i, agent in enumerate(data['agents']):
        # Check required fields
        if 'id' not in agent:
            errors.append(f"Agent {i+1}: missing 'id' field")
            continue
        
        aid = agent['id']
        
        # Check for duplicate IDs
        if aid in agent_ids:
            errors.append(f"Duplicate agent ID: {aid}")
        agent_ids.add(aid)
        
        # Check required fields
        required = ['name', 'type', 'description']
        for field in required:
            if field not in agent:
                errors.append(f"Agent {aid}: missing '{field}' field")
        
        # Check type validity
        if 'type' in agent:
            valid_types = ['problem', 'meta']
            if agent['type'] not in valid_types:
                errors.append(f"Agent {aid}: invalid type '{agent['type']}', must be one of {valid_types}")
        
        # Check mode_support
        if 'mode_support' in agent:
            valid_modes = ['classical', 'symbolic']
            for mode in agent['mode_support']:
                if mode not in valid_modes:
                    errors.append(f"Agent {aid}: invalid mode '{mode}' in mode_support")
    
    return errors, agent_ids

def validate_cross_review(data: Dict, problem_ids: Set[str], agent_ids: Set[str]) -> List[str]:
    """Validate cross-review.yml structure."""
    errors = []
    
    if not data or 'cross_review' not in data:
        errors.append("Missing 'cross_review' key in cross-review.yml")
        return errors
    
    for problem_id, config in data['cross_review'].items():
        # Check problem exists
        if problem_ids and problem_id not in problem_ids:
            errors.append(f"Cross-review {problem_id}: problem not found in problems.yml")
        
        # Check primary_reviewer
        if 'primary_reviewer' in config:
            reviewer = config['primary_reviewer']
            if agent_ids and reviewer not in agent_ids:
                errors.append(f"Cross-review {problem_id}: primary_reviewer '{reviewer}' not found")
        
        # Check cross_reviewers
        if 'cross_reviewers' in config:
            for cr in config['cross_reviewers']:
                if 'agent' in cr:
                    agent = cr['agent']
                    if agent_ids and agent not in agent_ids:
                        errors.append(f"Cross-review {problem_id}: cross_reviewer '{agent}' not found")
                
                # Check priority
                if 'priority' in cr:
                    valid_priorities = ['critical', 'high', 'medium', 'low']
                    if cr['priority'] not in valid_priorities:
                        errors.append(f"Cross-review {problem_id}: invalid priority '{cr['priority']}'")
    
    return errors

def validate_results(data: Dict, problem_ids: Set[str], agent_ids: Set[str]) -> List[str]:
    """Validate results.yml structure."""
    errors = []
    
    if not data or 'results' not in data:
        errors.append("Missing 'results' key in results.yml")
        return errors
    
    result_ids: Set[str] = set()
    
    for i, result in enumerate(data['results']):
        # Check required fields
        if 'id' not in result:
            errors.append(f"Result {i+1}: missing 'id' field")
            continue
        
        rid = result['id']
        
        # Check for duplicate IDs
        if rid in result_ids:
            errors.append(f"Duplicate result ID: {rid}")
        result_ids.add(rid)
        
        # Check required fields
        required = ['problem', 'mode', 'title', 'status']
        for field in required:
            if field not in result:
                errors.append(f"Result {rid}: missing '{field}' field")
        
        # Check problem exists
        if 'problem' in result:
            prob = result['problem']
            if problem_ids and prob not in problem_ids:
                errors.append(f"Result {rid}: problem '{prob}' not found in problems.yml")
        
        # Check mode
        if 'mode' in result:
            valid_modes = ['classical', 'symbolic']
            if result['mode'] not in valid_modes:
                errors.append(f"Result {rid}: invalid mode '{result['mode']}'")
        
        # Check status
        if 'status' in result:
            valid_statuses = ['axiom', 'draft', 'review', 'proved', 'proved-symbolic', 'checked', 'published']
            if result['status'] not in valid_statuses:
                errors.append(f"Result {rid}: invalid status '{result['status']}'")
        
        # Check reviewers
        if 'reviewers' in result:
            for reviewer in result['reviewers']:
                if agent_ids and reviewer not in agent_ids:
                    errors.append(f"Result {rid}: reviewer '{reviewer}' not found")
    
    return errors

def validate_mode(data: Dict) -> List[str]:
    """Validate MODE.yml structure."""
    errors = []
    
    if not data:
        errors.append("MODE.yml is empty")
        return errors
    
    # Check required fields
    required = ['active_mode', 'author_repo', 'reviewer_repo']
    for field in required:
        if field not in data:
            errors.append(f"MODE.yml: missing '{field}' field")
    
    # Check active_mode
    if 'active_mode' in data:
        valid_modes = ['classical-author', 'symbolic-author', 'review-only']
        if data['active_mode'] not in valid_modes:
            errors.append(f"MODE.yml: invalid active_mode '{data['active_mode']}'")
    
    return errors

def main() -> int:
    """Main validation function."""
    print_info("Universe-0-0 Registry Validator")
    print_info("=" * 40)
    print()
    
    # Find repository root
    script_dir = Path(__file__).parent
    repo_root = script_dir.parent
    registry_dir = repo_root / 'registry'
    mode_file = repo_root / 'MODE.yml'
    
    all_errors: List[str] = []
    all_warnings: List[str] = []
    
    # Load and validate agents.yml first (needed for cross-validation)
    print_info("Validating agents.yml...")
    agents_path = registry_dir / 'agents.yml'
    agents_data, error = load_yaml(agents_path)
    agent_ids: Set[str] = set()
    
    if error:
        all_errors.append(f"agents.yml: {error}")
    else:
        errors, agent_ids = validate_agents(agents_data)
        all_errors.extend(errors)
        if not errors:
            print_ok(f"agents.yml: {len(agent_ids)} agents validated")
    
    # Load and validate problems.yml
    print_info("Validating problems.yml...")
    problems_path = registry_dir / 'problems.yml'
    problems_data, error = load_yaml(problems_path)
    problem_ids: Set[str] = set()
    
    if error:
        all_errors.append(f"problems.yml: {error}")
    else:
        errors = validate_problems(problems_data, agent_ids)
        all_errors.extend(errors)
        if not errors:
            problem_ids = {p['id'] for p in problems_data.get('problems', []) if 'id' in p}
            print_ok(f"problems.yml: {len(problem_ids)} problems validated")
    
    # Load and validate cross-review.yml
    print_info("Validating cross-review.yml...")
    cross_review_path = registry_dir / 'cross-review.yml'
    cross_review_data, error = load_yaml(cross_review_path)
    
    if error:
        all_errors.append(f"cross-review.yml: {error}")
    else:
        errors = validate_cross_review(cross_review_data, problem_ids, agent_ids)
        all_errors.extend(errors)
        if not errors:
            print_ok(f"cross-review.yml: validated")
    
    # Load and validate results.yml
    print_info("Validating results.yml...")
    results_path = registry_dir / 'results.yml'
    results_data, error = load_yaml(results_path)
    
    if error:
        all_errors.append(f"results.yml: {error}")
    else:
        errors = validate_results(results_data, problem_ids, agent_ids)
        all_errors.extend(errors)
        if not errors:
            result_count = len(results_data.get('results', []))
            print_ok(f"results.yml: {result_count} results validated")
    
    # Load and validate MODE.yml
    print_info("Validating MODE.yml...")
    mode_data, error = load_yaml(mode_file)
    
    if error:
        all_errors.append(f"MODE.yml: {error}")
    else:
        errors = validate_mode(mode_data)
        all_errors.extend(errors)
        if not errors:
            print_ok(f"MODE.yml: mode '{mode_data.get('active_mode', 'unknown')}' validated")
    
    # Print summary
    print()
    print_info("=" * 40)
    
    if all_errors:
        print_error(f"Validation FAILED with {len(all_errors)} error(s):")
        for error in all_errors:
            print_error(f"  - {error}")
        return 1
    else:
        print_ok("All registry files validated successfully!")
        return 0

if __name__ == '__main__':
    sys.exit(main())
