import AxiomaticMillenium.ExternalEvidenceCertificates

namespace AxiomaticMillenium.FinalRootClaimGate
open ExternalEvidenceCertificates

inductive Problem where
  | rh | pnp | ns | hodge | bsd | ym | beal
  deriving DecidableEq, Repr

structure ClaimGate (target : Problem → Prop) where
  evidence : ∀ k, Option (TerminalCertificate (target k))

def ready {P : Prop} : Option (TerminalCertificate P) → Bool
  | none => false
  | some _ => true

def universalGreen {target : Problem → Prop} (g : ClaimGate target) : Bool :=
  ready (g.evidence .rh) && ready (g.evidence .pnp) &&
  ready (g.evidence .ns) && ready (g.evidence .hodge) &&
  ready (g.evidence .bsd) && ready (g.evidence .ym) &&
  ready (g.evidence .beal)

def FinalRoot (target : Problem → Prop) : Type :=
  ∀ k, TerminalCertificate (target k)

def issue {target : Problem → Prop} (g : ClaimGate target)
    (h : ∀ k, ready (g.evidence k) = true) : FinalRoot target :=
  fun k => match he : g.evidence k with
    | some c => c
    | none => False.elim (by have hk := h k; rw [he] at hk; cases hk)

theorem rootSound {target : Problem → Prop} (r : FinalRoot target) :
    ∀ k, target k ∨ ¬ target k :=
  fun k => terminalSound (r k)

def emptyGate (target : Problem → Prop) : ClaimGate target :=
  ⟨fun _ => none⟩

theorem empty_not_green (target : Problem → Prop) :
    universalGreen (emptyGate target) = false := rfl

#print axioms AxiomaticMillenium.FinalRootClaimGate.issue
#print axioms AxiomaticMillenium.FinalRootClaimGate.rootSound
end AxiomaticMillenium.FinalRootClaimGate
