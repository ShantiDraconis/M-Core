import ATK.FinalRoot
namespace ATK.PassRoot
inductive Problem where
  | rh | ns | pnp | hodge | bsd | ym | poincare | beal
  deriving DecidableEq
-- Evidence propositions, not user-editable approval flags.
def PassClosed (localOK complete audit replay : Prop) : Prop :=
  localOK ∧ complete ∧ audit ∧ replay
def PassOpen (localOK complete audit replay : Prop) : Prop :=
  localOK ∧ ¬ PassClosed localOK complete audit replay
def FinalRoot (L C A R : Problem → Prop) : Prop :=
  ∀ p, PassClosed (L p) (C p) (A p) (R p)
theorem root_sound {L C A R : Problem → Prop}
    (h : FinalRoot L C A R) (p : Problem) : C p :=
  (h p).2.1
theorem open_blocks_root {L C A R : Problem → Prop} {p : Problem}
    (h : PassOpen (L p) (C p) (A p) (R p)) : ¬ FinalRoot L C A R :=
  fun root => h.2 (root p)
theorem root_of_evidence {L C A R : Problem → Prop}
    (l : ∀ p, L p) (c : ∀ p, C p) (a : ∀ p, A p) (r : ∀ p, R p) :
    FinalRoot L C A R := fun p => ⟨l p, c p, a p, r p⟩
-- Existing seven-statement ATK route; models and premises remain explicit.
theorem existing_route {M : ATK.ClosedMath.Models}
    (b : ATK.FinalRoot.PontesRestantes M)
    (o : ATK.FinalRoot.Produtores M) : ATK.FinalRoot.Raiz M :=
  ATK.FinalRoot.raiz_de_produtores b o
end ATK.PassRoot
#print axioms ATK.PassRoot.root_sound
#print axioms ATK.PassRoot.open_blocks_root
#print axioms ATK.PassRoot.root_of_evidence
#print axioms ATK.PassRoot.existing_route
