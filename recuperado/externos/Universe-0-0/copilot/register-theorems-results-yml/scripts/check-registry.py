#!/usr/bin/env python3
"""
Registry Consistency Checker
Validates that all registry files are consistent with each other.

Checks:
1. All problem IDs in results.yml exist in problems.yml
2. All agent IDs in results.yml exist in agents.yml
3. All problem IDs in cross-review.yml exist in problems.yml
4. All agent IDs in cross-review.yml exist in agents.yml
5. All axiom references are valid
6. Agent communication references are valid
"""

import sys
import yaml
from pathlib import Path


def load_yaml(filepath: Path) -> dict:
    """Load a YAML file and return its contents."""
    with open(filepath, 'r', encoding='utf-8') as f:
        return yaml.safe_load(f)


def check_registry():
    """Main validation function."""
    errors = []
    warnings = []
    stats = {}
    
    # Define paths
    registry_dir = Path(__file__).parent.parent / 'index' / 'registry'
    
    problems_file = registry_dir / 'problems.yml'
    agents_file = registry_dir / 'agents.yml'
    results_file = registry_dir / 'results.yml'
    cross_review_file = registry_dir / 'cross-review.yml'
    axioms_file = registry_dir / 'axioms.yml'
    
    # Check required files exist
    required_files = [problems_file, agents_file, results_file, cross_review_file, axioms_file]
    for f in required_files:
        if not f.exists():
            errors.append(f"Missing required file: {f}")
    
    if errors:
        return errors, warnings, stats
    
    # Load all registries
    problems_data = load_yaml(problems_file)
    agents_data = load_yaml(agents_file)
    results_data = load_yaml(results_file)
    cross_review_data = load_yaml(cross_review_file)
    axioms_data = load_yaml(axioms_file)
    
    # Build lookup sets
    problem_ids = {p['id'] for p in problems_data.get('problems', [])}
    agent_ids = {a['id'] for a in agents_data.get('agents', [])}
    result_ids = {r['id'] for r in results_data.get('results', [])}
    
    stats['problems'] = len(problem_ids)
    stats['agents'] = len(agent_ids)
    stats['results'] = len(result_ids)
    
    print(f"Found {len(problem_ids)} problems: {sorted(problem_ids)}")
    print(f"Found {len(agent_ids)} agents: {sorted(agent_ids)}")
    print(f"Found {len(result_ids)} results")
    
    # Validate results.yml
    print("\nValidating results.yml...")
    for result in results_data.get('results', []):
        result_id = result.get('id', 'UNKNOWN')
        
        # Check problem exists (null is allowed for core results)
        problem = result.get('problem')
        if problem is not None and problem not in problem_ids:
            errors.append(f"Result '{result_id}': Unknown problem '{problem}'")
        
        # Check agents exist
        for agent in result.get('agents', []):
            if agent not in agent_ids:
                errors.append(f"Result '{result_id}': Unknown agent '{agent}'")
        
        # Check mode is valid
        mode = result.get('mode')
        if mode not in ['classical', 'symbolic']:
            warnings.append(f"Result '{result_id}': Mode should be 'classical' or 'symbolic', got '{mode}'")
        
        # Check status is valid
        status = result.get('status')
        if status not in ['draft', 'proved', 'checked', 'published']:
            warnings.append(f"Result '{result_id}': Invalid status '{status}'")
    
    # Validate cross-review.yml
    print("\nValidating cross-review.yml...")
    cross_review_count = 0
    for review in cross_review_data.get('cross_reviews', []):
        problem = review.get('problem')
        
        # Check problem exists
        if problem not in problem_ids:
            errors.append(f"Cross-review: Unknown problem '{problem}'")
        
        # Check primary agent exists
        primary = review.get('primary_agent')
        if primary not in agent_ids:
            errors.append(f"Cross-review for '{problem}': Unknown primary agent '{primary}'")
        
        # Check cross-reviewers exist
        for reviewer in review.get('cross_reviewers', []):
            agent = reviewer.get('agent')
            if agent not in agent_ids:
                errors.append(f"Cross-review for '{problem}': Unknown reviewer agent '{agent}'")
            cross_review_count += 1
    
    stats['cross_reviews'] = cross_review_count
    
    # Validate problems.yml guardian_agents and cross_review_agents
    print("\nValidating problems.yml agents...")
    for problem in problems_data.get('problems', []):
        problem_id = problem.get('id', 'UNKNOWN')
        
        # Check guardian agents
        for agent in problem.get('guardian_agents', []):
            if agent not in agent_ids:
                errors.append(f"Problem '{problem_id}': Unknown guardian agent '{agent}'")
        
        # Check cross-review agents (if present)
        for agent in problem.get('cross_review_agents', []):
            if agent not in agent_ids:
                errors.append(f"Problem '{problem_id}': Unknown cross-review agent '{agent}'")
    
    # Validate agents.yml communication references
    print("\nValidating agents.yml communication references...")
    for agent in agents_data.get('agents', []):
        agent_id = agent.get('id', 'UNKNOWN')
        comm = agent.get('communication', {})
        
        # Check reports_to, coordinates_with, supports, oversees
        for field in ['reports_to', 'coordinates_with', 'supports', 'oversees']:
            for ref_agent in comm.get(field, []):
                if ref_agent not in agent_ids:
                    warnings.append(f"Agent '{agent_id}': Unknown {field} reference '{ref_agent}'")
    
    # Validate axioms.yml
    print("\nValidating axioms.yml...")
    axiom_count = 0
    
    # Define axiom categories (centralized for maintainability)
    axiom_categories = ['foundation_axioms', 'i_constant_axioms', 'collapse_axioms', 
                        'geometric_axioms', 'classical_axioms']
    
    # Count axioms from all categories
    for category in axiom_categories:
        axioms = axioms_data.get(category, [])
        if isinstance(axioms, list):
            axiom_count += len(axioms)
    
    stats['axioms'] = axiom_count
    print(f"Found {axiom_count} axioms")
    
    # Validate axiom problem and agent references (exclude classical_axioms which has different structure)
    validation_categories = ['foundation_axioms', 'i_constant_axioms', 'collapse_axioms', 'geometric_axioms']
    for category in validation_categories:
        for axiom in axioms_data.get(category, []):
            axiom_id = axiom.get('id', 'UNKNOWN')
            used_by = axiom.get('used_by', {})
            
            # Check problem references
            for problem in used_by.get('problems', []):
                if problem not in problem_ids:
                    warnings.append(f"Axiom '{axiom_id}': Unknown problem reference '{problem}'")
            
            # Check agent references
            for agent in used_by.get('agents', []):
                if agent not in agent_ids:
                    warnings.append(f"Axiom '{axiom_id}': Unknown agent reference '{agent}'")
    
    return errors, warnings, stats


def main():
    """Run the registry checker."""
    print("=" * 60)
    print("Registry Consistency Checker")
    print("=" * 60)
    
    errors, warnings, stats = check_registry()
    
    # Print statistics
    print("\n📊 Registry Statistics:")
    for key, value in stats.items():
        print(f"   {key}: {value}")
    
    # Print warnings
    if warnings:
        print(f"\n⚠️  {len(warnings)} warnings:")
        for w in warnings:
            print(f"  - {w}")
    
    # Print errors
    if errors:
        print(f"\n❌ {len(errors)} errors:")
        for e in errors:
            print(f"  - {e}")
        print("\nRegistry validation FAILED")
        sys.exit(1)
    else:
        print("\n✅ Registry validation PASSED")
        print(f"   ({len(warnings)} warnings)")
        sys.exit(0)


if __name__ == '__main__':
    main()
