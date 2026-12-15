import Mathlib

/-!
# Reconvergence theory witnesses (new in M-Core, REC02–REC05, P12, the 89709 orbit)

Candidate module: listed in `gate/candidates.txt`, not imported by `ATK.lean`. Lemma names checked
against Mathlib `56a00585` and Lean `v4.35.0` sources; not yet compiled.
-/

namespace ATK.PiDigest.ReconvergenceTheory

/-- Circular distance on decimal digits. -/
def circ (a b : ℕ) : ℕ := min ((a + 10 - b) % 10) ((b + 10 - a) % 10)
def circEnergy (x y : List ℕ) : ℕ := (List.zipWith (fun a b => circ a b ^ 2) x y).sum
def circDist (x y : List ℕ) : ℕ := (List.zipWith circ x y).sum

/-- REC03: 012345 vs 987654 has circular energy 46 and distance 14 (the transcripts' "70" is not
reproduced by any of the energies defined there). -/
theorem energy_progressions : circEnergy [0,1,2,3,4,5] [9,8,7,6,5,4] = 46 := by decide
theorem dist_progressions : circDist [0,1,2,3,4,5] [9,8,7,6,5,4] = 14 := by decide
/-- REC03: measured against the complement operator the residual energy is 0. -/
theorem energy_after_complement : circEnergy ([0,1,2,3,4,5].map (9 - ·)) [9,8,7,6,5,4] = 0 := by
  decide
/-- P12: under uniform digits the mean circular curvature energy is 85/10 = 8.5. -/
theorem uniform_circular_energy : ((List.range 10).map fun k => min k (10 - k) ^ 2).sum = 85 := by
  decide

/-- REC05: an invariant of every generator is an invariant of every composite chain. -/
theorem invariant_foldr {X A : Type*} (I : X → A) (Ts : List (X → X))
    (h : ∀ T ∈ Ts, ∀ x, I (T x) = I x) (x : X) : I (Ts.foldr (· ∘ ·) id x) = I x := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih =>
    simp only [List.foldr_cons, Function.comp_apply]
    rw [h T (by simp), ih (fun S hS => h S (by simp [hS]))]

abbrev D := ZMod 10
def diff1 (l : List D) : List D := List.zipWith (fun a b => b - a) l l.tail

/-- Orbit of 89709: complement 10290, reversal 90798, modular differences (1,8,3,9), (7,5,6), (8,1), (3). -/
theorem orbit_89709 :
    ([8,9,7,0,9] : List D).map (9 - ·) = [1,0,2,9,0] ∧
    ([8,9,7,0,9] : List D).reverse = [9,0,7,9,8] ∧
    diff1 [8,9,7,0,9] = [1,8,3,9] ∧
    diff1 (diff1 [8,9,7,0,9]) = [7,5,6] ∧
    diff1 (diff1 (diff1 [8,9,7,0,9])) = [8,1] ∧
    diff1 (diff1 (diff1 (diff1 [8,9,7,0,9]))) = [3] := by
  decide

/-- Gaps between the seven recorded occurrences of 89709: three of six are multiples of 3
(the iid expectation is two). -/
theorem gaps_89709_mod3 :
    36444 % 3 = 0 ∧ 15933 % 3 = 0 ∧ 11646 % 3 = 0 ∧
    83761 % 3 ≠ 0 ∧ 42050 % 3 ≠ 0 ∧ 37891 % 3 ≠ 0 := by
  decide

#print axioms energy_progressions
#print axioms dist_progressions
#print axioms energy_after_complement
#print axioms uniform_circular_energy
#print axioms invariant_foldr
#print axioms orbit_89709
#print axioms gaps_89709_mod3

end ATK.PiDigest.ReconvergenceTheory
