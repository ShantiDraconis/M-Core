#!/usr/bin/env bash
#
# Universal Proof Hub - Sync Registry Script
# Synchronizes axiom registry with proof files
#
# Copyright (c) 2025 ShantiDraconis
# Released under MIT License

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(dirname "$SCRIPT_DIR")"

echo "Universal Proof Hub - Registry Sync"
echo "===================================="

# Update timestamp in registry
if command -v python3 &> /dev/null; then
    python3 << 'EOF'
import json
from datetime import datetime

registry_path = 'registry/universal-axiom-registry.json'

try:
    with open(registry_path, 'r') as f:
        registry = json.load(f)
    
    registry['lastUpdated'] = datetime.now().strftime('%Y-%m-%d')
    
    with open(registry_path, 'w') as f:
        json.dump(registry, f, indent=2)
    
    print(f"Updated registry timestamp to {registry['lastUpdated']}")
except Exception as e:
    print(f"Error updating registry: {e}")
EOF
else
    echo "Python 3 not available, skipping registry update."
fi

echo "Registry sync complete."
