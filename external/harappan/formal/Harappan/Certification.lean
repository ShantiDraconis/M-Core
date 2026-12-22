import Harappan.Topology
import Harappan.Translation
import Harappan.Syntax
import Harappan.Morphology
namespace Harappan
theorem registry_alignment :
    proposedReadings.map Prod.fst = corpus.map Prod.fst :=
  Eq.trans readings_ids isa_ids
end Harappan
#print axioms Harappan.registry_alignment
#print axioms Harappan.isolated_vertex_rank
#print axioms Harappan.interpretation_append
