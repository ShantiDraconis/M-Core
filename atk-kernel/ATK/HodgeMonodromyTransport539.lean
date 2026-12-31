import HodgeFaithfulSection538
namespace ATK.HodgeMonodromyTransport539
open ATK.HodgeOficial ATK.HodgeFaithfulSection538
noncomputable section
/-- A faithful cohomology transport and actual cycle transfer must commute
    with the original cycle class maps to transport a native section. -/
theorem section_transport {C : ConstrucoesHodge} (hC : Coerente C)
    (W W' : VariedadeProjetivaLisa) (p : ℕ)
    (U : ActualHodgeClasses C W p ≃ ActualHodgeClasses C W' p)
    (Z : ActualCycles W p → ActualCycles W' p)
    (hcomm : ∀ z, nativeProjection hC W' p (Z z) = U (nativeProjection hC W p z))
    (hs : SectionAt hC W p) : SectionAt hC W' p := by
  obtain ⟨s,hs⟩ := hs
  refine ⟨fun a => Z (s (U.symm a)), ?_⟩
  intro a
  rw [hcomm, hs (U.symm a), U.apply_symm_apply]

theorem section_transport_iff {C : ConstrucoesHodge} (hC : Coerente C)
    (W W' : VariedadeProjetivaLisa) (p : ℕ)
    (U : ActualHodgeClasses C W p ≃ ActualHodgeClasses C W' p)
    (Z : ActualCycles W p → ActualCycles W' p)
    (Z' : ActualCycles W' p → ActualCycles W p)
    (hcomm : ∀ z, nativeProjection hC W' p (Z z) = U (nativeProjection hC W p z))
    (hcomm' : ∀ z, nativeProjection hC W p (Z' z) = U.symm (nativeProjection hC W' p z)) :
    SectionAt hC W p ↔ SectionAt hC W' p :=
  ⟨section_transport hC W W' p U Z hcomm,
   section_transport hC W' W p U.symm Z' hcomm'⟩

/-- The realization of one class transfers through the same concrete cycle
    square; this is the exact Hodge content missing from a bare monodromy path. -/
theorem class_transport {C : ConstrucoesHodge} (hC : Coerente C)
    (W W' : VariedadeProjetivaLisa) (p : ℕ)
    (U : ActualHodgeClasses C W p ≃ ActualHodgeClasses C W' p)
    (Z : ActualCycles W p → ActualCycles W' p)
    (hcomm : ∀ z, nativeProjection hC W' p (Z z) = U (nativeProjection hC W p z))
    (a : ActualHodgeClasses C W p)
    (ha : ∃ z : ActualCycles W p, nativeProjection hC W p z = a) :
    ∃ z : ActualCycles W' p, nativeProjection hC W' p z = U a := by
  obtain ⟨z,hz⟩ := ha
  exact ⟨Z z,by rw [hcomm,hz]⟩

#print axioms section_transport
#print axioms section_transport_iff
#print axioms class_transport
end
end ATK.HodgeMonodromyTransport539
