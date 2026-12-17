import ComplementaryRoot
import Lean
namespace ShantiCoexistence.PiDifferential

def continuation (x : Nat → Nat) (p : Nat → Nat) (k i j : Nat) : Int :=
  Int.ofNat (x (p i + k + j))

def delta (M : Nat → Nat → Int) (i j : Nat) : Int :=
  M (i+1) j - M i j

def displacement (M : Nat → Nat → Int) (a j : Nat) : Nat → Int
  | 0 => 0
  | n+1 => displacement M a j n + delta M (a+n) j

theorem telescoping (M : Nat → Nat → Int) (a j n : Nat) :
    displacement M a j n = M (a+n) j - M a j := by
  induction n with
  | zero => simp [displacement]
  | succ n ih =>
    change displacement M a j n + delta M (a+n) j = M (a+(n+1)) j - M a j
    rw [ih, delta, Nat.add_succ]
    omega

theorem reconvergence (M : Nat → Nat → Int) (a j n : Nat) :
    displacement M a j n = 0 ↔ M (a+n) j = M a j := by
  rw [telescoping]
  omega

theorem row_reconvergence (M : Nat → Nat → Int) (a n : Nat) :
    (∀ j, displacement M a j n = 0) ↔ (∀ j, M (a+n) j = M a j) :=
  ⟨fun h j => (reconvergence M a j n).mp (h j),
   fun h j => (reconvergence M a j n).mpr (h j)⟩

theorem displacement_comp (M : Nat → Nat → Int) (a j m n : Nat) :
    displacement M a j (m+n) =
      displacement M a j m + displacement M (a+m) j n := by
  simp only [telescoping, Nat.add_assoc]
  omega

theorem modular_reconvergence (M : Nat → Nat → Int) (a j n : Nat) :
    displacement M a j n % 10 = 0 ↔ (M (a+n) j) % 10 = (M a j) % 10 := by
  rw [telescoping]
  omega

theorem decimal_delta_bound (M : Nat → Nat → Int) (i j : Nat)
    (ha : 0 ≤ M i j) (hb : M i j ≤ 9)
    (hc : 0 ≤ M (i+1) j) (hd : M (i+1) j ≤ 9) :
    -9 ≤ delta M i j ∧ delta M i j ≤ 9 := by
  unfold delta
  omega

theorem complement_delta (M : Nat → Nat → Int) (i j : Nat) :
    delta (fun a b => 9 - M a b) i j = - delta M i j := by
  unfold delta
  omega

def energy (M : Nat → Nat → Int) (a j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => energy M a j n + (delta M (a+n) j).natAbs ^ 2

theorem energy_monotone_step (M : Nat → Nat → Int) (a j n : Nat) :
    energy M a j n ≤ energy M a j (n+1) := by
  change energy M a j n ≤ energy M a j n + (delta M (a+n) j).natAbs ^ 2
  exact Nat.le_add_right _ _

theorem complement_energy (M : Nat → Nat → Int) (a j n : Nat) :
    energy (fun i k => 9 - M i k) a j n = energy M a j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change energy (fun i k => 9 - M i k) a j n + (delta (fun i k => 9 - M i k) (a+n) j).natAbs ^ 2 = energy M a j n + (delta M (a+n) j).natAbs ^ 2
    rw [ih, complement_delta, Int.natAbs_neg]

def exampleRows (i : Nat) (_ : Nat) : Int := if i = 1 then 1 else 0

theorem return_nonzero_energy :
    displacement exampleRows 0 0 2 = 0 ∧ energy exampleRows 0 0 2 = 2 := by
  decide

end ShantiCoexistence.PiDifferential
