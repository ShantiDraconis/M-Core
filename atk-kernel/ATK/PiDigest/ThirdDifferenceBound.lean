import Mathlib

/-!
# P23/P24: exact bound of the third difference of decimal digits (new in M-Core)

`Δ³ = d₃ − 3d₂ + 3d₁ − d₀` satisfies `|Δ³| ≤ 36`, so `Δ³ ≡ 0 (mod m) ⇔ Δ³ = 0` for every
`m ≥ 37`. The transcripts state it "for any modulus"; `third_diff_threshold_sharp` shows it fails
at `m = 36`, and mod 10 it fails as well (996 036 modular vs 303 146 exact annulments).

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. Lemma names checked
against Mathlib `56a00585` and Lean `v4.35.0` sources; not yet compiled.
-/

namespace ATK.PiDigest.ThirdDifferenceBound

theorem third_diff_bound (a b c d : ℕ) (ha : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9) (hd : d ≤ 9) :
    -36 ≤ (d : ℤ) - 3 * c + 3 * b - a ∧ (d : ℤ) - 3 * c + 3 * b - a ≤ 36 := by
  omega

theorem third_diff_mod_exact (a b c d : ℕ) (ha : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9) (hd : d ≤ 9)
    (m : ℤ) (hm : 37 ≤ m) (h : m ∣ (d : ℤ) - 3 * c + 3 * b - a) :
    (d : ℤ) - 3 * c + 3 * b - a = 0 := by
  apply Int.eq_zero_of_abs_lt_dvd h
  rw [abs_lt]
  constructor <;> omega

theorem third_diff_threshold_sharp :
    (36 : ℤ) ∣ ((9:ℕ) : ℤ) - 3 * ((0:ℕ) : ℤ) + 3 * ((9:ℕ) : ℤ) - ((0:ℕ) : ℤ) ∧
    ((9:ℕ) : ℤ) - 3 * ((0:ℕ) : ℤ) + 3 * ((9:ℕ) : ℤ) - ((0:ℕ) : ℤ) ≠ 0 := by
  norm_num

#print axioms third_diff_bound
#print axioms third_diff_mod_exact
#print axioms third_diff_threshold_sharp

end ATK.PiDigest.ThirdDifferenceBound
