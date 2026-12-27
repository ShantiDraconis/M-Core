import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Basic

/- Repair of actual source CRTNormalization.lean (blob
671236134fd2b85cf1d9c79a8809e4e588df71c7): canonical remainders,
zero/one moduli, exclusive primesBelow endpoint and decimal normalization. -/
namespace ATK.HorizonCRTRepair

structure ModularSpec where
  moduli : List ℕ
  residues : List ℕ
  length_eq : moduli.length = residues.length
  pairwise_coprime : ∀ i j, i ≠ j → ∀ (hi : i < moduli.length) (hj : j < moduli.length),
      Nat.Coprime (moduli.get ⟨i, hi⟩) (moduli.get ⟨j, hj⟩)

def modulus (s : ModularSpec) (i : Fin s.moduli.length) := s.moduli.get i

def residue (s : ModularSpec) (i : Fin s.moduli.length) :=
  s.residues.get ⟨i.val, s.length_eq ▸ i.isLt⟩

def Canonical (s : ModularSpec) : Prop :=
  ∀ i, residue s i % modulus s i = residue s i

def Satisfies (s : ModularSpec) (x : ℕ) : Prop :=
  ∀ i, x % modulus s i = residue s i

theorem spec_pairwise (s : ModularSpec) :
    (List.finRange s.moduli.length).Pairwise (fun i j => Nat.Coprime (modulus s i) (modulus s j)) := by
  apply List.Nodup.pairwise_of_forall_ne (List.nodup_finRange _)
  intro i _ j _ hij
  apply s.pairwise_coprime i.val j.val
  · intro h
    exact hij (Fin.ext h)

-- No restriction to positive moduli is necessary for existence, provided
-- literal remainder values are valid.  The modulo-zero case is exact equality.
theorem crt_solution_exists_iff (s : ModularSpec) :
    (∃ x, Satisfies s x) ↔ Canonical s := by
  constructor
  · rintro ⟨x,hx⟩ i
    rw [← hx i, Nat.mod_mod]
  · intro h
    let w := Nat.chineseRemainderOfList (residue s) (modulus s)
      (List.finRange _) (spec_pairwise s)
    refine ⟨w.val, fun i => ?_⟩
    have hm := w.prop i (List.mem_finRange i)
    exact (show w.val % modulus s i = residue s i % modulus s i from hm).trans (h i)

theorem crt_uniqueness (s : ModularSpec) {x y : ℕ}
    (hx : Satisfies s x) (hy : Satisfies s y) :
    x ≡ y [MOD s.moduli.prod] := by
  have h : x ≡ y [MOD ((List.finRange s.moduli.length).map (modulus s)).prod] :=
    (Nat.modEq_list_map_prod_iff (spec_pairwise s)).mpr
      fun i _ => (hx i).trans (hy i).symm
  have heq : (List.finRange s.moduli.length).map (modulus s) = s.moduli := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_get _
  rw [heq] at h
  exact h

def TailSpec (b k x : ℕ) : Prop := x % (b^k) = 1

theorem residue_one_iff (m : ℕ) : 1 % m = 1 ↔ m ≠ 1 := by
  constructor
  · intro h hm
    simp [hm] at h
  · intro h
    by_cases hz : m = 0
    · simp [hz]
    · exact Nat.mod_eq_of_lt (by omega)

theorem one_dvd_shift (m L t : ℕ) (h : m ∣ L) :
    (1 + L*t) ≡ 1 [MOD m] :=
  Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left h t)

theorem prescribed_tails_cofinal (b k : ℕ) (s : ModularSpec)
    (hb : 1 < b^k) (hm : ∀ i, 1 < modulus s i) :
    ∀ N : ℕ, ∃ x ≥ N, TailSpec b k x ∧ ∀ i, x % modulus s i = 1 := by
  intro N
  let L := b^k * s.moduli.prod
  have hprod : 0 < s.moduli.prod := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hm0 := List.prod_eq_zero_iff.mp h0
    obtain ⟨i,hi⟩ := List.get_of_mem hm0
    have h := hm i
    change 1 < s.moduli.get i at h
    omega
  have hL : 0 < L := Nat.mul_pos (by omega) hprod
  have hge : N ≤ 1+L*N := by
    have := Nat.mul_le_mul_right N (show 1 ≤ L by omega)
    omega
  have ht : (1+L*N) ≡ 1 [MOD b^k] := one_dvd_shift _ _ _ (dvd_mul_right _ _)
  refine ⟨1+L*N,hge, ?_, ?_⟩
  · exact (show (1+L*N) % (b^k) = 1 % (b^k) from ht).trans (Nat.mod_eq_of_lt hb)
  · intro i
    have hi : modulus s i ∣ s.moduli.prod := List.dvd_prod (List.get_mem s.moduli i)
    have hd : modulus s i ∣ L := dvd_mul_of_dvd_right hi _
    exact (show (1+L*N) % modulus s i = 1 % modulus s i from one_dvd_shift _ _ _ hd).trans
      (Nat.mod_eq_of_lt (hm i))

-- The original primorial used primesBelow 97, hence omitted 97 itself.
def originalBase : ℕ := (Nat.primesBelow 97).prod id
def correctedBase : ℕ := primorial 97

theorem original_base_omits_97 : ¬ 97 ∣ originalBase := by
  intro h
  have hp : Nat.Prime 97 := by decide
  obtain ⟨p,hpm,hd⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
  exact (not_le_of_gt (Nat.lt_of_mem_primesBelow hpm))
    (Nat.le_of_dvd (Nat.prime_of_mem_primesBelow hpm).pos hd)

theorem corrected_base_includes (p : ℕ) (hp : Nat.Prime p) (hb : p ≤ 97) :
    p ∣ correctedBase := hp.dvd_primorial_iff.mpr hb

theorem crt_primorial_tail (k : ℕ) (hk : 0 < k) :
    ∃ x : ℕ, (∀ p, Nat.Prime p → p ≤ 97 → x % p = 1) ∧ TailSpec 10 k x := by
  refine ⟨1, ?_, ?_⟩
  · intro p hp _
    exact Nat.mod_eq_of_lt hp.one_lt
  · exact Nat.mod_eq_of_lt (one_lt_pow₀ (by decide : 1 < (10 : ℕ)) (by omega))

theorem normalized_tail_and_residue {m p x : ℕ} (hm : 1 < m)
    (hc : Nat.Coprime m p) :
    ∃ y, y % m = 1 ∧ y % p = x % p := by
  let y := Nat.chineseRemainder hc 1 x
  exact ⟨y.val, (show y.val % m = 1 % m from y.prop.1).trans (Nat.mod_eq_of_lt hm),
    y.prop.2⟩

-- Original source, including truncated natural subtraction.
def normalize_decimal_tail (x k : ℕ) : ℕ :=
  let r := x % (10^k)
  if r = 1 then x else x + (1-r)

theorem original_normalization_breaks_residue :
    Nat.Prime 3 ∧ Nat.Coprime (10^1) 3 ∧ 10 % 3 = 1 ∧
      normalize_decimal_tail 10 1 % 3 ≠ 1 := by decide

theorem original_normalization_breaks_tail :
    normalize_decimal_tail 8 1 % (10^1) ≠ 1 := by decide

theorem tail_lift_iff {m r e : ℕ} :
    (∃ x, x % m = r % m ∧ x % (m^e) = r) ↔ r % (m^e) = r := by
  constructor
  · rintro ⟨x,_,h⟩
    rw [← h,Nat.mod_mod]
  · intro h
    exact ⟨r,rfl,h⟩

end ATK.HorizonCRTRepair

#print axioms ATK.HorizonCRTRepair.spec_pairwise
#print axioms ATK.HorizonCRTRepair.crt_solution_exists_iff
#print axioms ATK.HorizonCRTRepair.crt_uniqueness
#print axioms ATK.HorizonCRTRepair.residue_one_iff
#print axioms ATK.HorizonCRTRepair.one_dvd_shift
#print axioms ATK.HorizonCRTRepair.prescribed_tails_cofinal
#print axioms ATK.HorizonCRTRepair.original_base_omits_97
#print axioms ATK.HorizonCRTRepair.corrected_base_includes
#print axioms ATK.HorizonCRTRepair.crt_primorial_tail
#print axioms ATK.HorizonCRTRepair.normalized_tail_and_residue
#print axioms ATK.HorizonCRTRepair.original_normalization_breaks_residue
#print axioms ATK.HorizonCRTRepair.original_normalization_breaks_tail
#print axioms ATK.HorizonCRTRepair.tail_lift_iff
