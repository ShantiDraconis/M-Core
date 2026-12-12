# Mutual attack on T55–T57

Let C55,C56,C57 be the sets of primitive counterexamples in the three residual families. Each node receives all applicable proved arithmetic, modular and geometric constraints. A cross-node edge requires a proved map between candidate sets or a shared invariant; disjoint signatures alone do not supply such maps.

For each node C_i, a sound exclusion operator F_i maps a candidate set to a subset containing every genuine counterexample. Joint iteration on the product of the three sets preserves every genuine counterexample, provided each cross-node constraint is proved independently. If the resulting product-lattice greatest fixed point is the tuple of empty sets, all three exclusions follow. An empty Cartesian product alone is insufficient: each component must be empty.

For an explicit shared invariant, in T56 (p,p,q) the odd defect supports S_p and S_q are disjoint. In T57 (p,q,r) the triple intersection is empty. In T55 (4,p,q) the intersection S_p∩S_q lies in the quartic base. These facts constrain candidates but do not imply emptiness. No valid transfer between the three candidate families has yet been exhibited.

Policy: simultaneous reciprocal constraint propagation; independent proof provenance; no cyclic assumptions; terminal promotion only after all three component exclusions and remaining bridge inputs are proved. No Lean build or terminal proof in this step.