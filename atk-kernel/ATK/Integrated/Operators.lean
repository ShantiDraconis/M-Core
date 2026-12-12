import ATK.Integrated.NumericClasses
namespace ATK.Integrated
def transport {P Q : Prop} (f : P → Q) (e : EvidenceClass P) : EvidenceClass Q :=
  match e with
  | .positive p => .positive (f p)
  | _ => .unknown
def combine {P Q : Prop} (p : EvidenceClass P) (q : EvidenceClass Q) : EvidenceClass (P ∧ Q) :=
  match p,q with
  | .positive a,.positive b => .positive ⟨a,b⟩
  | .negative a,_ => .negative (fun h => a h.1)
  | _,.negative b => .negative (fun h => b h.2)
  | _,_ => .unknown
theorem transport_positive {P Q : Prop} (f : P → Q) (p : P) :
    transport f (.positive p) = .positive (f p) := rfl
end ATK.Integrated
#print axioms ATK.Integrated.transport_positive
