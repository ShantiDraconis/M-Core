import ShantiDraconis
import Coexistence
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic

namespace ShantiCoexistence.HistoricalIntegrated

abbrev RationalCarrier := Carrier ℚ
abbrev RealCarrier := Carrier ℝ
abbrev ComplexCarrier := Carrier ℂ

theorem rational_add_assoc (x y z : RationalCarrier) :
    liftBinary (fun a b : ℚ => a + b) (liftBinary (fun a b : ℚ => a + b) x y) z =
      liftBinary (fun a b : ℚ => a + b) x (liftBinary (fun a b : ℚ => a + b) y z) :=
  lift_associative _ add_assoc x y z

theorem real_add_assoc (x y z : RealCarrier) :
    liftBinary (fun a b : ℝ => a + b) (liftBinary (fun a b : ℝ => a + b) x y) z =
      liftBinary (fun a b : ℝ => a + b) x (liftBinary (fun a b : ℝ => a + b) y z) :=
  lift_associative _ add_assoc x y z

theorem complex_add_assoc (x y z : ComplexCarrier) :
    liftBinary (fun a b : ℂ => a + b) (liftBinary (fun a b : ℂ => a + b) x y) z =
      liftBinary (fun a b : ℂ => a + b) x (liftBinary (fun a b : ℂ => a + b) y z) :=
  lift_associative _ add_assoc x y z

theorem rational_mul_assoc (x y z : RationalCarrier) :
    liftBinary (fun a b : ℚ => a * b) (liftBinary (fun a b : ℚ => a * b) x y) z =
      liftBinary (fun a b : ℚ => a * b) x (liftBinary (fun a b : ℚ => a * b) y z) :=
  lift_associative _ mul_assoc x y z

theorem real_mul_assoc (x y z : RealCarrier) :
    liftBinary (fun a b : ℝ => a * b) (liftBinary (fun a b : ℝ => a * b) x y) z =
      liftBinary (fun a b : ℝ => a * b) x (liftBinary (fun a b : ℝ => a * b) y z) :=
  lift_associative _ mul_assoc x y z

theorem complex_mul_assoc (x y z : ComplexCarrier) :
    liftBinary (fun a b : ℂ => a * b) (liftBinary (fun a b : ℂ => a * b) x y) z =
      liftBinary (fun a b : ℂ => a * b) x (liftBinary (fun a b : ℂ => a * b) y z) :=
  lift_associative _ mul_assoc x y z

theorem no_merge_identity : ¬ ∃ e : State, ∀ s : State, merge e s = s := by
  rintro ⟨e, h⟩
  have ht := h State.t
  have hf := h State.f
  cases e <;> simp [merge] at *

theorem historical_seven_claims :
    MCore.Real.Claim1To7Only.Claim1To7Evidence
      MCore.Real.SevenCertificateBridge.canonicalSevenEndpoint :=
  MCore.Real.Claim1To7Only.canonicalClaim1To7

end ShantiCoexistence.HistoricalIntegrated
