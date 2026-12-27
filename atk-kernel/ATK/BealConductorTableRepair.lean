import ATK.BealT59ConductorRepair
import Mathlib.NumberTheory.Divisors
namespace ATK.BealConductorTableRepair
open ATK.BealT59ConductorRepair ATK.BealSpecificationRepair
abbrev T59CandidateAdmissibleLevel := T59ResidualCandidate → Nat → Prop
abbrev T59CandidateLevelTable := T59ResidualCandidate → List Nat

/-- Exact historical type, now instantiated with B01's structural
predicate rather than an unidentified actual Frey conductor. -/
structure T59CertifiedCandidateLevelTable
    (AdmissibleLevel : T59CandidateAdmissibleLevel) where
  levels : T59CandidateLevelTable
  nonempty : ∀ d : T59ResidualCandidate, levels d ≠ []
  sound : ∀ (d : T59ResidualCandidate) (N : Nat),
      N ∈ levels d → AdmissibleLevel d N
  complete : ∀ (d : T59ResidualCandidate) (N : Nat),
      AdmissibleLevel d N → N ∈ levels d

def candidateLevels (d : T59ResidualCandidate) : List Nat :=
  (List.range (levelEnvelope d + 1)).filter (fun N => decide (N ∣ levelEnvelope d))

theorem candidateLevels_exact (d : T59ResidualCandidate) (N : Nat) :
    N ∈ candidateLevels d ↔ B01ConductorLevel d N := by
  simp only [candidateLevels,List.mem_filter,List.mem_range,decide_eq_true_eq]
  rw [B01ConductorLevel_iff_dvd_envelope]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (envelope_pos d) h),h⟩⟩

def structuralLevelTable : T59CertifiedCandidateLevelTable B01ConductorLevel where
  levels := candidateLevels
  nonempty := by
    intro d h
    have hm := (candidateLevels_exact d (levelEnvelope d)).mpr (envelope_level d)
    rw [h] at hm
    exact List.not_mem_nil hm
  sound := fun d N => (candidateLevels_exact d N).mp
  complete := fun d N => (candidateLevels_exact d N).mpr

#print axioms candidateLevels_exact
#print axioms structuralLevelTable
end ATK.BealConductorTableRepair
