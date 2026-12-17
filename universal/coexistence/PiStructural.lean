import ComplementaryRoot
import Lean
namespace ShantiCoexistence.PiStructural

def centered (x : Nat) : Int := 2 * Int.ofNat x - 9
def prefix (x : Nat → Nat) : Nat → Int
  | 0 => 0
  | n+1 => prefix x n + centered (x n)
def interval (x : Nat → Nat) (a : Nat) : Nat → Int
  | 0 => 0
  | n+1 => interval x a n + centered (x (a+n))

theorem prefix_interval (x : Nat → Nat) (a n : Nat) :
    prefix x (a+n) = prefix x a + interval x a n := by
  induction n with
  | zero => simp [prefix, interval]
  | succ n ih =>
    change prefix x (a+(n+1)) = prefix x a + (interval x a n + centered (x (a+n)))
    rw [Nat.add_succ]
    change prefix x (a+n) + centered (x (a+n)) = _
    rw [ih, Int.add_assoc]

theorem residual_zero_iff (x : Nat → Nat) (a n : Nat) :
    interval x a n = 0 ↔ prefix x (a+n) = prefix x a := by
  rw [prefix_interval]
  omega

theorem residual_difference (x : Nat → Nat) (a n : Nat) :
    prefix x (a+n) - prefix x a = interval x a n := by
  rw [prefix_interval]
  omega

theorem interval_composition (x : Nat → Nat) (a m n : Nat) :
    interval x a (m+n) = interval x a m + interval x (a+m) n := by
  have h1 := prefix_interval x a (m+n)
  have h2 := prefix_interval x (a+m) n
  have h3 := prefix_interval x a m
  rw [Nat.add_assoc] at h2
  omega

def countTrue {A : Type} (p : A → Bool) : List A → Nat
  | [] => 0
  | x::xs => (if p x then 1 else 0) + countTrue p xs

theorem count_complement {A : Type} (p : A → Bool) (xs : List A) :
    countTrue p xs + countTrue (fun x => ! p x) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [countTrue,h] <;> omega

theorem count_append {A : Type} (p : A → Bool) (xs ys : List A) :
    countTrue p (xs ++ ys) = countTrue p xs + countTrue p ys := by
  induction xs with
  | nil => simp [countTrue]
  | cons x xs ih => simp [countTrue,ih,Nat.add_assoc]

theorem balanced_pair (a : Nat) (h : a ≤ 9) :
    centered a + centered (9-a) = 0 := by
  unfold centered
  omega

theorem even_length_reconvergence (x : Nat → Nat) (a n : Nat)
    (h : interval x a n = 0) : n % 2 = 0 := by
  have hp : ∀ k, ∃ z : Int, interval x a k = 2*z - 9*Int.ofNat k := by
    intro k
    induction k with
    | zero => exact ⟨0, by decide⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨z + Int.ofNat (x (a+k)), ?_⟩
      rw [interval,hz]
      unfold centered
      omega
  obtain ⟨z,hz⟩ := hp n
  omega
end ShantiCoexistence.PiStructural
