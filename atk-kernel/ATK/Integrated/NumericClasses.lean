import ATK.Integrated.Foundations
namespace ATK.Integrated
inductive EvidenceClass (P : Prop) : Type
  | unknown
  | positive : P → EvidenceClass P
  | negative : (¬ P) → EvidenceClass P
def code {P : Prop} : EvidenceClass P → Option Int
  | .unknown => none
  | .positive _ => some 1
  | .negative _ => some (-1)
theorem positive_sound {P : Prop} (e : EvidenceClass P) (h : code e = some 1) : P := by
  cases e with
  | unknown => simp [code] at h
  | positive p => exact p
  | negative n => simp [code] at h
end ATK.Integrated
#print axioms ATK.Integrated.positive_sound
