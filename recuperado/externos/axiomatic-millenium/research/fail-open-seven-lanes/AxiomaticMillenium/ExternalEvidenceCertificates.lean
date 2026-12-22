import AxiomaticMillenium.IntegratedCyclicResearch

namespace AxiomaticMillenium.ExternalEvidenceCertificates

universe u

structure MaterialCertificate (T : Type u) where
  producer : T

inductive TerminalCertificate (P : Prop) : Type
  | proof (h : P)
  | refutation (h : ¬ P)

def materialToTerminal {T : Type u} {P : Prop}
    (c : MaterialCertificate T) (bridge : T → P) :
    TerminalCertificate P := .proof (bridge c.producer)

def counterexampleToTerminal {T : Type u} {P : Prop}
    (c : MaterialCertificate T) (bridge : T → ¬ P) :
    TerminalCertificate P := .refutation (bridge c.producer)

theorem terminalSound {P : Prop} (c : TerminalCertificate P) :
    P ∨ ¬ P := by
  cases c with
  | proof h => exact Or.inl h
  | refutation h => exact Or.inr h

theorem exclusive {P : Prop} (p : P) (n : ¬ P) : False := n p

def cyclicCertificate {I M F : Prop}
    (c : CyclicClosure.Cycle I M F) (anchor : I ∨ M ∨ F) :
    TerminalCertificate (I ∧ M ∧ F) :=
  .proof (IntegratedCyclicResearch.closeFromAny c anchor)

def portfolio {K : Type u} {P : K → Prop}
    (certs : ∀ k, TerminalCertificate (P k)) :
    ∀ k, P k ∨ ¬ P k := fun k => terminalSound (certs k)

#print axioms AxiomaticMillenium.ExternalEvidenceCertificates.materialToTerminal
#print axioms AxiomaticMillenium.ExternalEvidenceCertificates.counterexampleToTerminal
#print axioms AxiomaticMillenium.ExternalEvidenceCertificates.cyclicCertificate

end AxiomaticMillenium.ExternalEvidenceCertificates
