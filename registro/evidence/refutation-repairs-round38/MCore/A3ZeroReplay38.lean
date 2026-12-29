import MCore.A3Zero
import ATK.Indeterminacy

open Filter Topology Set
namespace MCore.A3ZeroReplay38

noncomputable def quotient (p : ℝ × ℝ) : ℝ := p.1 / (p.1 + p.2)

theorem path₁ : Tendsto (fun t : ℝ => quotient (t, 0)) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [quotient, ne_of_gt (show 0 < t from ht)]

theorem path₂ : Tendsto (fun t : ℝ => quotient (0, t)) (𝓝[>] 0) (𝓝 0) := by
  simpa [quotient] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => 0) (𝓝[>] 0) (𝓝 0))

/-- Exact original type, instantiated by the two actual paths above. -/
def pathFailure : TwoPathLimitFailure := ⟨1, 0, one_ne_zero⟩

theorem witness_both_limits :
    Tendsto (fun t : ℝ => quotient (t, 0)) (𝓝[>] 0) (𝓝 pathFailure.limit₁) ∧
    Tendsto (fun t : ℝ => quotient (0, t)) (𝓝[>] 0) (𝓝 pathFailure.limit₂) :=
  ⟨path₁, path₂⟩

theorem original_consumer :
    ¬ ∃ L : ℝ, L = pathFailure.limit₁ ∧ L = pathFailure.limit₂ :=
  no_path_independent_extension pathFailure

end MCore.A3ZeroReplay38
#print axioms MCore.A3ZeroReplay38.path₁
#print axioms MCore.A3ZeroReplay38.path₂
#print axioms MCore.A3ZeroReplay38.pathFailure
#print axioms MCore.A3ZeroReplay38.witness_both_limits
#print axioms MCore.A3ZeroReplay38.original_consumer
