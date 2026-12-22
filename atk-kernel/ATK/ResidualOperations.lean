namespace Shanti.ResidualOperations

def Residual {X : Type} (A B : X → Prop) (x : X) : Prop :=
  ¬ A x ∧ ¬ B x

theorem restrictResidual {X : Type} {A B C D : X → Prop}
    (f : ∀ x, A x → C x) (g : ∀ x, B x → D x)
    {x : X} (h : Residual C D x) : Residual A B x :=
  ⟨fun a => h.1 (f x a), fun b => h.2 (g x b)⟩

theorem complementTransfer {A B P : Prop}
    (f : A → P) (g : B → ¬ P) : A → ¬ B :=
  fun a b => g b (f a)

theorem counterexamplePullback {A B P : Prop}
    (f : A → B) (a : A) (np : ¬ P) : ¬ (B → P) :=
  fun g => np (g (f a))

theorem strengthenNecessary {A B P : Prop}
    (a : A) (np : ¬ P) (f : A ∧ B → P) : ¬ B :=
  fun b => np (f ⟨a,b⟩)

def combine {P Q : Prop} (p : PSum P (¬ P)) (q : PSum Q (¬ Q)) :
    PSum (P ∧ Q) (¬ (P ∧ Q)) :=
  match p, q with
  | .inl hp, .inl hq => .inl ⟨hp,hq⟩
  | .inr np, _ => .inr (fun h => np h.1)
  | .inl _, .inr nq => .inr (fun h => nq h.2)

theorem extendDomain {X : Type} {A P : X → Prop}
    (known : ∀ x, A x → P x)
    (remaining : ∀ x, ¬ A x → P x)
    (dec : ∀ x, Decidable (A x)) : ∀ x, P x :=
  fun x => match dec x with
    | .isTrue h => known x h
    | .isFalse h => remaining x h

#print axioms restrictResidual
#print axioms complementTransfer
#print axioms counterexamplePullback
#print axioms strengthenNecessary
#print axioms combine
#print axioms extendDomain
end Shanti.ResidualOperations
