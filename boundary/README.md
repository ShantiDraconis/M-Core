# Boundary semantics — proposed extension

Separate exact values, directional filters, extended values, partial operations and path-dependent limits. 0+ and 0- denote approach filters, not new real numbers. 0° is reserved until defined by the author. Ordinals, cardinals, hyperreals and complex compactifications require separate typed adapters; no universal arithmetic is assumed.

## Theorem 1: no continuous extension of division at (0,0)
For t>0, (ct,t) tends to (0,0) and ct/t=c for every real c. A continuous extension would have to equal every c, contradiction. Moreover paths (t,t²) and (-t,t²) yield positive and negative infinity. Thus the extended-real cluster set is the entire extended real line.

## Theorem 2: regularized direction has path-dependent joint limit
F(w,e)=w/sqrt(|w|²+e²), e>0. For fixed e, F(0,e)=0. For w=e v, F=v/sqrt(1+|v|²). Every vector q with |q|<1 occurs by choosing v=q/sqrt(1-|q|²). Every unit vector q occurs as limit along w=t q,e=t². Since |F|<=1, the joint cluster set at (0,0) is exactly the closed unit ball. Hence no continuous joint extension exists. This does not preclude fixed-field almost-everywhere convergence or weak convergence.

## Ten module interfaces (planned)
ZERO: zero loci; INFINITY: typed extended values; LIMIT: filters; INDETERMINATE: cluster sets; DIVISION: partial vs totalized division; INFINITESIMAL: explicitly chosen nonstandard model; SINGULARITY: extension criteria; COMPACTIFICATION: topology-specific boundaries; TRANSFINITE: ordinal/cardinal distinction; BRIDGE: proved compatibility maps.

Paper proofs only. No Lean certification or Millennium target closure. Exact G1 regularization compatibility remains to be checked.
