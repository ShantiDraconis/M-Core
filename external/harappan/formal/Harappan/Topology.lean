import Harappan.Algebra
namespace Harappan
structure GraphCounts where
  vertices : Nat
  edges : Nat
  components : Nat
def cycleRank (g : GraphCounts) : Int :=
  (g.edges : Int) - (g.vertices : Int) + (g.components : Int)
theorem isolated_vertex_rank (g : GraphCounts) :
    cycleRank ⟨g.vertices+1,g.edges,g.components+1⟩ = cycleRank g := by
  simp [cycleRank]
  omega
end Harappan
