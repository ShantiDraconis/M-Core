import ATK.ConsolidatedProof
import ATK.Integrated.Semantics
namespace ATK.Integrated
open ATK.ConsolidatedProof
def subsets : Finset (Finset ExtendedNode) :=
  (Finset.univ : Finset ExtendedNode).powerset.erase ∅
theorem connection_coverage (a b : ExtendedNode) : (a,b) ∈ extendedPairs :=
  extended_pair_coverage a b
end ATK.Integrated
#print axioms ATK.Integrated.connection_coverage
