import ATK.BealResidualPrimeRepair
namespace ATK.BealSpecificationRepair
open ATK.BealResidualPrimeRepair

/-- Exact definitions recovered from historical BealSpecification.lean. -/
structure BealData where
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  x_gt_two : 2 < x
  y_gt_two : 2 < y
  z_gt_two : 2 < z
  equation : a ^ x + b ^ y = c ^ z

def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def CommonPrime (a b c : Nat) : Prop :=
  ∃ p : Nat, IsPrime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c
def BealConjectureQ : Prop := ∀ d : BealData, CommonPrime d.a d.b d.c

theorem isPrime_iff_natPrime (p : Nat) : IsPrime p ↔ p.Prime :=
  Nat.prime_def.symm

theorem exact_T43_compatibility (p x y z : Nat) :
    (IsPrime p ∧ 2 < p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) ↔
      compatible p x y z := by
  simp only [compatible,isPrime_iff_natPrime]

theorem commonPrime_from_ab (d : BealData) (h : ¬ d.a.Coprime d.b) :
    CommonPrime d.a d.b d.c := by
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd d.a d.b ≠ 1 from h)
  have ha := hpg.trans (Nat.gcd_dvd_left d.a d.b)
  have hb := hpg.trans (Nat.gcd_dvd_right d.a d.b)
  have hs : p ∣ d.a^d.x + d.b^d.y :=
    Nat.dvd_add (dvd_pow ha (by have := d.x_gt_two; omega))
      (dvd_pow hb (by have := d.y_gt_two; omega))
  rw [d.equation] at hs
  exact ⟨p,(isPrime_iff_natPrime p).mpr hp,ha,hb,hp.dvd_of_dvd_pow hs⟩

theorem commonPrime_from_ac (d : BealData) (h : ¬ d.a.Coprime d.c) :
    CommonPrime d.a d.b d.c := by
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd d.a d.c ≠ 1 from h)
  have ha := hpg.trans (Nat.gcd_dvd_left d.a d.c)
  have hc := hpg.trans (Nat.gcd_dvd_right d.a d.c)
  have hax : p ∣ d.a^d.x := dvd_pow ha (by have := d.x_gt_two; omega)
  have hcz : p ∣ d.a^d.x + d.b^d.y := by
    rw [d.equation]
    exact dvd_pow hc (by have := d.z_gt_two; omega)
  have hb := hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right hax).mpr hcz)
  exact ⟨p,(isPrime_iff_natPrime p).mpr hp,ha,hb,hc⟩

theorem commonPrime_from_bc (d : BealData) (h : ¬ d.b.Coprime d.c) :
    CommonPrime d.a d.b d.c := by
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd d.b d.c ≠ 1 from h)
  have hb := hpg.trans (Nat.gcd_dvd_left d.b d.c)
  have hc := hpg.trans (Nat.gcd_dvd_right d.b d.c)
  have hby : p ∣ d.b^d.y := dvd_pow hb (by have := d.y_gt_two; omega)
  have hcz : p ∣ d.a^d.x + d.b^d.y := by
    rw [d.equation]
    exact dvd_pow hc (by have := d.z_gt_two; omega)
  have ha := hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left hby).mpr hcz)
  exact ⟨p,(isPrime_iff_natPrime p).mpr hp,ha,hb,hc⟩

theorem no_commonPrime_iff_pairwise (d : BealData) :
    (¬ CommonPrime d.a d.b d.c) ↔
       d.a.Coprime d.b ∧ d.a.Coprime d.c ∧ d.b.Coprime d.c := by
  constructor
  · intro h
    classical
    exact ⟨Classical.byContradiction (fun h' => h (commonPrime_from_ab d h')),
      Classical.byContradiction (fun h' => h (commonPrime_from_ac d h')),
      Classical.byContradiction (fun h' => h (commonPrime_from_bc d h'))⟩
  · rintro ⟨hab,hac,hbc⟩ ⟨p,hp,ha,hb,hc⟩
    have hg : p ∣ Nat.gcd d.a d.b := Nat.dvd_gcd ha hb
    have hg1 : Nat.gcd d.a d.b = 1 := hab
    rw [hg1] at hg
    exact ((isPrime_iff_natPrime p).mp hp).not_dvd_one hg

theorem exact_Beal_iff_noCoprimeSolutions :
    BealConjectureQ ↔ noCoprimeSolutions := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz hab hac hbc heq
    let d : BealData := ⟨a,b,c,x,y,z,ha,hb,hc,hx,hy,hz,heq⟩
    exact ((no_commonPrime_iff_pairwise d).mpr ⟨hab,hac,hbc⟩) (h d)
  · intro h d
    by_contra hn
    obtain ⟨hab,hac,hbc⟩ := (no_commonPrime_iff_pairwise d).mp hn
    exact h d.a d.b d.c d.x d.y d.z d.a_pos d.b_pos d.c_pos
      d.x_gt_two d.y_gt_two d.z_gt_two hab hac hbc d.equation

theorem exact_Beal_iff_reduced : BealConjectureQ ↔ noReducedSolutions :=
  exact_Beal_iff_noCoprimeSolutions.trans noCoprimeSolutions_iff_reduced

#print axioms isPrime_iff_natPrime
#print axioms exact_T43_compatibility
#print axioms commonPrime_from_ab
#print axioms commonPrime_from_ac
#print axioms commonPrime_from_bc
#print axioms no_commonPrime_iff_pairwise
#print axioms exact_Beal_iff_noCoprimeSolutions
#print axioms exact_Beal_iff_reduced
end ATK.BealSpecificationRepair
