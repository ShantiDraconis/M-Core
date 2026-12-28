import ATK.UnifiedPolarity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ATK.ClosureLinks

theorem residual_equiv {P C R : Prop}
    (decomposition : P ↔ C ∧ R) (common : C) : P ↔ R :=
  ⟨fun p => (decomposition.mp p).2,
   fun r => decomposition.mpr ⟨common, r⟩⟩

def residualResolution {P C R : Prop}
    (decomposition : P ↔ C ∧ R) (common : C)
    (w : Outcome R) : Outcome P :=
  transferOutcome (residual_equiv decomposition common).symm w

def conjunctionResolution {P Q : Prop} :
    Outcome P → Outcome Q → Outcome (P ∧ Q)
  | .proved p, .proved q => .proved ⟨p,q⟩
  | .refuted np, _ => .refuted (fun h => np h.1)
  | .proved _, .refuted nq => .refuted (fun h => nq h.2)

theorem incompatible {P Q : Prop} (h : P → Q → False)
    (p : P) : Q → False := h p

theorem residual_lower_bound {a b c : ℝ}
    (h : a ≤ b) (k : b ≤ c) : a ≤ c := le_trans h k

end ATK.ClosureLinks
