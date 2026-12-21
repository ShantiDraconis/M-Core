import Lean

namespace ShantiDraconis.Trabalho.BealCrossSieve

-- Number-class arithmetic and finite decision certificates, not conjecture assumptions.
theorem power5_table11 (n : Fin 11) :
    n.val ^ 5 % 11 = 0 ∨ n.val ^ 5 % 11 = 1 ∨ n.val ^ 5 % 11 = 10 := by
  revert n
  decide

theorem power5_table31 (n : Fin 31) :
    n.val ^ 5 % 31 = 0 ∨ n.val ^ 5 % 31 = 1 ∨ n.val ^ 5 % 31 = 5 ∨
    n.val ^ 5 % 31 = 6 ∨ n.val ^ 5 % 31 = 25 ∨ n.val ^ 5 % 31 = 26 ∨
    n.val ^ 5 % 31 = 30 := by
  revert n
  decide

theorem square_table11 (n : Fin 11) :
    n.val ^ 2 % 11 = 0 ∨ n.val ^ 2 % 11 = 1 ∨ n.val ^ 2 % 11 = 3 ∨
    n.val ^ 2 % 11 = 4 ∨ n.val ^ 2 % 11 = 5 ∨ n.val ^ 2 % 11 = 9 := by
  revert n
  decide

theorem fifth_power11 (c k : Nat) :
    c ^ (5*k) % 11 = 0 ∨ c ^ (5*k) % 11 = 1 ∨ c ^ (5*k) % 11 = 10 := by
  have t := power5_table11 ⟨c^k % 11, Nat.mod_lt _ (by decide)⟩
  rw [Nat.mul_comm 5 k, Nat.pow_mul, Nat.pow_mod]
  exact t

theorem fifth_power31 (c k : Nat) :
    c ^ (5*k) % 31 = 0 ∨ c ^ (5*k) % 31 = 1 ∨ c ^ (5*k) % 31 = 5 ∨
    c ^ (5*k) % 31 = 6 ∨ c ^ (5*k) % 31 = 25 ∨ c ^ (5*k) % 31 = 26 ∨
    c ^ (5*k) % 31 = 30 := by
  have t := power5_table31 ⟨c^k % 31, Nat.mod_lt _ (by decide)⟩
  rw [Nat.mul_comm 5 k, Nat.pow_mul, Nat.pow_mod]
  exact t

theorem even_power11 (c k : Nat) :
    c ^ (2*k) % 11 = 0 ∨ c ^ (2*k) % 11 = 1 ∨ c ^ (2*k) % 11 = 3 ∨
    c ^ (2*k) % 11 = 4 ∨ c ^ (2*k) % 11 = 5 ∨ c ^ (2*k) % 11 = 9 := by
  have t := square_table11 ⟨c^k % 11, Nat.mod_lt _ (by decide)⟩
  rw [Nat.mul_comm 2 k, Nat.pow_mul, Nat.pow_mod]
  exact t

theorem one_class_stable (a x m : Nat) (hm : 1 < m) (ha : a % m = 1) :
    a ^ x % m = 1 := by
  rw [Nat.pow_mod, ha, Nat.one_pow, Nat.mod_eq_of_lt hm]

-- Direct arithmetic exclusions for arbitrary other exponents, including the residual.
theorem exclusion_mod11 (a b c x y k : Nat)
    (h : (a^x % 11 + b^y % 11) % 11 = 2) :
    a^x + b^y ≠ c^(5*k) := by
  intro eq
  have hc := fifth_power11 c k
  have he := congrArg (fun n : Nat => n % 11) eq
  rw [Nat.add_mod] at he
  omega

theorem exclusion_mod31 (a b c x y k : Nat)
    (h : (a^x % 31 + b^y % 31) % 31 = 2) :
    a^x + b^y ≠ c^(5*k) := by
  intro eq
  have hc := fifth_power31 c k
  have he := congrArg (fun n : Nat => n % 31) eq
  rw [Nat.add_mod] at he
  omega

theorem two_unit_classes_mod11 (a b c x y k : Nat)
    (ha : a % 11 = 1) (hb : b % 11 = 1) :
    a^x + b^y ≠ c^(5*k) := by
  apply exclusion_mod11
  rw [one_class_stable a x 11 (by decide) ha, one_class_stable b y 11 (by decide) hb]

theorem two_unit_classes_mod31 (a b c x y k : Nat)
    (ha : a % 31 = 1) (hb : b % 31 = 1) :
    a^x + b^y ≠ c^(5*k) := by
  apply exclusion_mod31
  rw [one_class_stable a x 31 (by decide) ha, one_class_stable b y 31 (by decide) hb]

-- When fifth powers sum to a nonzero square modulo 11, both are -1.
theorem two_fifths_square_classes (a b c p q r : Nat)
    (ha : a^(5*p) % 11 ≠ 0) (hb : b^(5*q) % 11 ≠ 0)
    (hc : c^(2*r) % 11 ≠ 0) (eq : a^(5*p) + b^(5*q) = c^(2*r)) :
    a^(5*p) % 11 = 10 ∧ b^(5*q) % 11 = 10 ∧ c^(2*r) % 11 = 9 := by
  have h1 := fifth_power11 a p
  have h2 := fifth_power11 b q
  have h3 := even_power11 c r
  have he := congrArg (fun n : Nat => n % 11) eq
  rw [Nat.add_mod] at he
  omega

-- A concrete residual signature (3,4,5), no theorem concerning Beal is assumed.
theorem signature_345_unit_class (a b c : Nat) (ha : a % 11 = 1)
    (hb : b % 11 = 1) : a^3 + b^4 ≠ c^5 := by
  exact two_unit_classes_mod11 a b c 3 4 1 ha hb

end ShantiDraconis.Trabalho.BealCrossSieve
