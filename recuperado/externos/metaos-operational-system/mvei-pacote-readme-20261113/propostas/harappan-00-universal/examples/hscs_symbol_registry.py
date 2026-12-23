#!/usr/bin/env python
"""
Example usage of the HSCS Symbol Registry

This script demonstrates loading and using the symbols_master.csv registry.
"""

from pathlib import Path
from harappan.hscs import SymbolRegistry, Valence, Trajectory


def main():
    # Determine the path to symbols_master.csv
    repo_root = Path(__file__).parent.parent
    csv_path = repo_root / "data" / "symbols" / "symbols_master.csv"
    
    print("=" * 70)
    print("HSCS Symbol Registry - Example Usage")
    print("=" * 70)
    print()
    
    # Load the symbol registry
    print(f"Loading symbols from: {csv_path}")
    registry = SymbolRegistry.load_csv(csv_path)
    print(f"Successfully loaded {len(registry)} symbols")
    print()
    
    print("-" * 70)
    print("Symbol Listing:")
    print("-" * 70)
    
    # Display all symbols
    for symbol_id in sorted(registry.ids()):
        symbol = registry.get(symbol_id)
        
        print(f"\nSymbol ID: {symbol.id}")
        print(f"  Operator: {symbol.hs_operator}")
        print(f"  Family: {symbol.family}")
        print(f"  Gestalt: {symbol.gestalt}")
        print(f"  Archetype: {symbol.archetype}")
        print(f"  Valence: {symbol.valence.value}")
        print(f"  Trajectory: {symbol.trajectory.value}")
        print(f"  Accepts Quantity: {symbol.accepts_quantity}")
        print(f"  Accepts Metadata: {symbol.accepts_metadata}")
        print(f"  Can Start: {symbol.can_start}")
        print(f"  Can End: {symbol.can_end}")
        print(f"  Confidence: {symbol.confidence_overall:.2f}")
        if symbol.notes:
            print(f"  Notes: {symbol.notes}")
    
    print()
    print("-" * 70)
    print("Symbol Lookup Examples:")
    print("-" * 70)
    
    # Example: Get a specific symbol
    print("\nExample 1: Get symbol with ID 1")
    sym1 = registry.get(1)
    print(f"  → {sym1.hs_operator}: {sym1.notes}")
    
    # Example: Safe lookup with maybe_get
    print("\nExample 2: Safe lookup (maybe_get)")
    sym999 = registry.maybe_get(999)
    if sym999:
        print(f"  → Found: {sym999.hs_operator}")
    else:
        print("  → Symbol 999 not found (returns None)")
    
    # Example: Filter by valence
    print("\nExample 3: Filter symbols by valence")
    param_symbols = [
        registry.get(sid) for sid in registry.ids()
        if registry.get(sid).valence == Valence.PARAM
    ]
    print(f"  → Found {len(param_symbols)} PARAM symbols:")
    for sym in param_symbols:
        print(f"     - {sym.hs_operator}")
    
    # Example: Filter by trajectory
    print("\nExample 4: Filter symbols by trajectory")
    refine_symbols = [
        registry.get(sid) for sid in registry.ids()
        if registry.get(sid).trajectory == Trajectory.REFINE_STATE
    ]
    print(f"  → Found {len(refine_symbols)} symbols with 'refine_state' trajectory")
    
    print()
    print("=" * 70)
    print("Example Complete!")
    print("=" * 70)


if __name__ == "__main__":
    main()
