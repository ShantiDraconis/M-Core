import ATK.BealCommonPrimeBoundary
import Mathlib.Data.Nat.Squarefree
namespace ATK.BealT59ConductorRepair
open ATK.BealSpecificationRepair ATK.BealResidualPrimeRepair ATK.BealCommonPrimeBoundary
def T7ReducedExponent (r : Nat) : Prop :=
  2 < r ∧ (r = 4 ∨ IsPrime r)

def T11PairCommonDivisor (q a b : Nat) : Prop :=
  1 < q ∧ q ∣ a ∧ q ∣ b

def T11PairwisePrimitive (a b c : Nat) : Prop :=
  (¬ ∃ q : Nat, T11PairCommonDivisor q a b) ∧
  (¬ ∃ q : Nat, T11PairCommonDivisor q a c) ∧
  (¬ ∃ q : Nat, T11PairCommonDivisor q b c)

def T12Even (n : Nat) : Prop :=
  2 ∣ n

def T12ExactlyOneEven (a b c : Nat) : Prop :=
  (T12Even a ∧ ¬ T12Even b ∧ ¬ T12Even c) ∨
  (¬ T12Even a ∧ T12Even b ∧ ¬ T12Even c) ∨
  (¬ T12Even a ∧ ¬ T12Even b ∧ T12Even c)

def T45EqualOddPrimeSignature (x y z : Nat) : Prop :=
  ∃ ell : Nat,
    IsPrime ell ∧
    2 < ell ∧
    x = ell ∧
    y = ell ∧
    z = ell

def T45MixedReducedSignature (x y z : Nat) : Prop :=
  T7ReducedExponent x ∧
  T7ReducedExponent y ∧
  T7ReducedExponent z ∧
  ¬ T45EqualOddPrimeSignature x y z

def T49AllFour (x y z : Nat) : Prop :=
  x = 4 ∧ y = 4 ∧ z = 4

structure T59ResidualCandidate where
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  x_reduced : T7ReducedExponent x
  y_reduced : T7ReducedExponent y
  z_reduced : T7ReducedExponent z
  equation : a ^ x + b ^ y = c ^ z
  pairwisePrimitive : T11PairwisePrimitive a b c
  exactlyOneEven : T12ExactlyOneEven a b c
  mixed : T45MixedReducedSignature x y z
  notAllFour : ¬ T49AllFour x y z

/-- Transport historical T7 definition to the exact independent divisor producer. -/
theorem reduced_iff_allowed (e : Nat) : T7ReducedExponent e ↔ allowed e := by
  unfold T7ReducedExponent allowed
  rw [isPrime_iff_natPrime]
  constructor
  · rintro ⟨h,he|hp⟩
    · exact Or.inl he
    · exact Or.inr ⟨hp,h⟩
  · rintro (rfl | ⟨hp,h⟩)
    · exact ⟨by decide,Or.inl rfl⟩
    · exact ⟨h,Or.inr hp⟩

theorem allowed_dvd_allowed_eq {e n : Nat} (he : allowed e) (hn : allowed n) (hd : e ∣ n) :
    e = n := by
  rcases hn with rfl | ⟨hp,hp2⟩
  · rcases he with rfl | ⟨he,he2⟩
    · rfl
    · have hd' : e ∣ 2*2 := by simpa using hd
      rcases he.dvd_mul.mp hd' with h | h <;>
        exact False.elim ((not_le_of_gt he2) (Nat.le_of_dvd (by decide) h))
  · exact (Nat.dvd_prime_two_le hp (by have := allowed_gt_two he; omega)).mp hd

/-- Stronger explicit residual boundary: a genuine T59 mixed-signature
candidate outside equal-prime and all-four branches has exponent gcd ≤ 2. -/
theorem T59_exponent_gcd_le_two (d : T59ResidualCandidate) :
    Nat.gcd d.x (Nat.gcd d.y d.z) ≤ 2 := by
  have hx := (reduced_iff_allowed _).mp d.x_reduced
  have hy := (reduced_iff_allowed _).mp d.y_reduced
  have hz := (reduced_iff_allowed _).mp d.z_reduced
  by_contra h
  have hg : 2 < Nat.gcd d.x (Nat.gcd d.y d.z) := by omega
  obtain ⟨e,he,hex,hey,hez⟩ := (common_reduced_exponent_iff
    (by have := allowed_gt_two hx; omega)
    (by have := allowed_gt_two hy; omega)
    (by have := allowed_gt_two hz; omega)).mpr hg
  have ex := (allowed_dvd_allowed_eq he hx hex).symm
  have ey := (allowed_dvd_allowed_eq he hy hey).symm
  have ez := (allowed_dvd_allowed_eq he hz hez).symm
  rcases he with rfl | ⟨hp,hp2⟩
  · exact d.notAllFour ⟨ex,ey,ez⟩
  · exact d.mixed.2.2.2 ⟨e,(isPrime_iff_natPrime e).mpr hp,hp2,ex,ey,ez⟩

/-- The actual finite candidate-level envelope is the radical of abc.
This is a structural conductor bound, NOT an arithmetic Frey conductor. -/
def levelEnvelope (d : T59ResidualCandidate) : Nat :=
  ∏ p ∈ (d.a*d.b*d.c).primeFactors, p

def B01Squarefree (N : Nat) : Prop :=
  ∀ q : Nat, IsPrime q → ¬ q * q ∣ N

structure B01ConductorLevel (d : T59ResidualCandidate) (N : Nat) : Prop where
  pos : 0 < N
  squarefree : B01Squarefree N
  support : ∀ q : Nat, IsPrime q → q ∣ N → q ∣ d.a * d.b * d.c

theorem squarefree_iff (N : Nat) : B01Squarefree N ↔ Squarefree N := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp [B01Squarefree, isPrime_iff_natPrime, pow_two]

theorem envelope_pos (d : T59ResidualCandidate) : 0 < levelEnvelope d :=
  Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem envelope_squarefree (d : T59ResidualCandidate) : Squarefree (levelEnvelope d) := by
  unfold levelEnvelope
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) ?_
  · simp only [Function.onFun, id_eq, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).squarefree

theorem envelope_dvd_abc (d : T59ResidualCandidate) :
    levelEnvelope d ∣ d.a*d.b*d.c := Nat.prod_primeFactors_dvd _

theorem envelope_level (d : T59ResidualCandidate) : B01ConductorLevel d (levelEnvelope d) :=
  ⟨envelope_pos d,(squarefree_iff _).mpr (envelope_squarefree d),
    fun q _ h => h.trans (envelope_dvd_abc d)⟩

theorem B01ConductorLevel_prime_support {d : T59ResidualCandidate} {N q : Nat}
    (hN : B01ConductorLevel d N) (hq : IsPrime q) (hqN : q ∣ N) :
    q ∣ d.a*d.b*d.c := hN.support q hq hqN

theorem B01ConductorLevel_of_dvd {d : T59ResidualCandidate} {N M : Nat}
    (hN : B01ConductorLevel d N) (hMN : M ∣ N) (hM : 0 < M) :
    B01ConductorLevel d M := by
  exact ⟨hM,fun p hp h => hN.squarefree p hp (h.trans hMN),
    fun p hp h => hN.support p hp (h.trans hMN)⟩

/-- Exact characterization of ALL structurally admissible levels.
No claim that the actual lowered conductor is the largest one. -/
theorem B01ConductorLevel_iff_dvd_envelope (d : T59ResidualCandidate) (N : Nat) :
    B01ConductorLevel d N ↔ N ∣ levelEnvelope d := by
  constructor
  · intro hN
    have hs := (squarefree_iff N).mp hN.squarefree
    have hsub : N.primeFactors ⊆ (d.a*d.b*d.c).primeFactors := by
      intro p hp
      have hpn := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨hpn.1,hN.support p ((isPrime_iff_natPrime p).mpr hpn.1) hpn.2.1,
          (mul_pos (mul_pos d.a_pos d.b_pos) d.c_pos).ne'⟩
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  · intro h
    exact B01ConductorLevel_of_dvd (envelope_level d) h
      (Nat.pos_of_dvd_of_pos h (envelope_pos d))

#print axioms reduced_iff_allowed
#print axioms allowed_dvd_allowed_eq
#print axioms T59_exponent_gcd_le_two
#print axioms squarefree_iff
#print axioms envelope_pos
#print axioms envelope_squarefree
#print axioms envelope_dvd_abc
#print axioms envelope_level
#print axioms B01ConductorLevel_prime_support
#print axioms B01ConductorLevel_of_dvd
#print axioms B01ConductorLevel_iff_dvd_envelope
end ATK.BealT59ConductorRepair

