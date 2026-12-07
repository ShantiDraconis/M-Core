Inductive Problem := RH | NS | PNP | Hodge | BSD | YM | Poincare | Beal.
Definition PassClosed (l c a r : Prop) := l /\ c /\ a /\ r.
Definition PassOpen (l c a r : Prop) := l /\ ~ PassClosed l c a r.
Definition FinalRoot (L C A R : Problem -> Prop) :=
  forall p, PassClosed (L p) (C p) (A p) (R p).
Theorem root_sound : forall L C A R p, FinalRoot L C A R -> C p.
Proof. intros L C A R p H. specialize (H p). unfold PassClosed in H. tauto. Qed.
Theorem open_blocks_root : forall L C A R p,
 PassOpen (L p) (C p) (A p) (R p) -> ~ FinalRoot L C A R.
Proof. intros L C A R p H K. exact (proj2 H (K p)). Qed.
Theorem root_of_evidence : forall L C A R,
 (forall p, L p) -> (forall p, C p) -> (forall p, A p) ->
 (forall p, R p) -> FinalRoot L C A R.
Proof. intros L C A R Hl Hc Ha Hr p. unfold PassClosed. auto. Qed.
Print Assumptions root_sound.
Print Assumptions open_blocks_root.
Print Assumptions root_of_evidence.
