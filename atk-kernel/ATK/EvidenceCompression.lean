import Mathlib

namespace ATK.EvidenceCompression

inductive Status where
  | refuted | proved | unknown
  deriving DecidableEq, Repr

def code : Status → Nat
  | .refuted => 0
  | .proved => 1
  | .unknown => 2

def Sound (P : Prop) : Status → Prop
  | .refuted => ¬ P
  | .proved => P
  | .unknown => True

def meet : Status → Status → Status
  | .refuted, _ => .refuted
  | _, .refuted => .refuted
  | .proved, .proved => .proved
  | _, _ => .unknown

theorem meet_sound {P Q : Prop} {a b : Status}
    (ha : Sound P a) (hb : Sound Q b) :
    Sound (P ∧ Q) (meet a b) := by
  cases a <;> cases b <;> simp_all [Sound, meet]

inductive Stage where
  | evidence | dependency | modality | normalization
  | compression | limit | certification
  deriving DecidableEq, Repr

def stageCode : Stage → Nat
  | .evidence => 3
  | .dependency => 4
  | .modality => 5
  | .normalization => 6
  | .compression => 7
  | .limit => 8
  | .certification => 9

/-- Every transformation must preserve the represented proposition. -/
structure Step (P Q : Prop) where
  stage : Stage
  equivalent : P ↔ Q

theorem transport {P Q : Prop} (s : Step P Q) {a : Status}
    (h : Sound P a) : Sound Q a := by
  cases a with
  | refuted => exact fun hq => h (s.equivalent.mpr hq)
  | proved => exact s.equivalent.mp h
  | unknown => trivial

/-- Finite evidence accumulation; no convergence or completeness assumed. -/
def iterate (C : Prop → Prop) (P : Prop) : Nat → Prop
  | 0 => P
  | n+1 => C (iterate C P n)

theorem iterate_equiv (C : Prop → Prop) (h : ∀ P, C P ↔ P)
    (P : Prop) (n : Nat) : iterate C P n ↔ P := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (h (iterate C P n)).trans ih

/-- One explicit infinite semantics: conjunction of all finite stages. -/
def omega (C : Prop → Prop) (P : Prop) : Prop :=
  ∀ n, iterate C P n

theorem omega_equiv (C : Prop → Prop) (h : ∀ P, C P ↔ P)
    (P : Prop) : omega C P ↔ P := by
  constructor
  · intro hp
    exact hp 0
  · intro hp n
    exact (iterate_equiv C h P n).mpr hp

end ATK.EvidenceCompression

#print axioms ATK.EvidenceCompression.meet_sound
#print axioms ATK.EvidenceCompression.transport
#print axioms ATK.EvidenceCompression.omega_equiv
