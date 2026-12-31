import ATK.BSDSelmerPrimeArithmetic20261231
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GCDMonoid.Finset

open Classical WeierstrassCurve
open scoped BigOperators
namespace ATK.BSDShaFinitePairingTests
open ATK.FiniteTorsionLayers ATK.BSDRefinada ATK.BSDShaTorsion
open ATK.BSDEllipticSelmerUnconditional

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

/-- Every nonzero torsion element has a nonzero prime-annihilated multiple.
This uses the least positive annihilator, not a chosen prime spectrum. -/
theorem nonzero_prime_multiple (x : G) (hx : x ≠ 0)
    (ht : ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    ∃ (p k : ℕ), p.Prime ∧ k • x ≠ 0 ∧ p • (k • x) = 0 := by
  let n := Nat.find ht
  have hn : 0 < n := (Nat.find_spec ht).1
  have hkill : n • x = 0 := (Nat.find_spec ht).2
  have hn1 : n ≠ 1 := by
    intro h
    rw [h,one_nsmul] at hkill
    exact hx hkill
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn1
  let k := n / p
  have hkp : p * k = n := Nat.mul_div_cancel' hpd
  have hk : 0 < k := by
    by_cases hz : k = 0
    · rw [hz,mul_zero] at hkp
      exact (hn.ne' hkp.symm).elim
    · exact Nat.pos_of_ne_zero hz
  have hkn : k < n := Nat.div_lt_self hn hp.one_lt
  refine ⟨p,k,hp,?_,?_⟩
  · intro hz
    have hh : n ≤ k := Nat.find_min' ht ⟨hk,hz⟩
    omega
  · rw [← mul_nsmul,Nat.mul_comm k p,hkp,hkill]

/-- Testing only prime-order elements suffices to separate *all* torsion
elements by the very same finite family of right-hand pairing tests. -/
theorem separation_from_prime_tests
    (ht : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    {ι : Type*} (y : ι → G) (b : G →+ (G →+ A))
    (hsep : ∀ (p : ℕ), p.Prime → ∀ x : G, x ≠ 0 → p • x = 0 →
      ∃ i, b x (y i) ≠ 0)
    (x : G) (hz : ∀ i, b x (y i) = 0) : x = 0 := by
  by_contra hx
  obtain ⟨p,k,hp,hkx,hkill⟩ := nonzero_prime_multiple x hx (ht x)
  obtain ⟨i,hi⟩ := hsep p hp _ hkx hkill
  apply hi
  rw [map_nsmul]
  change k • b x (y i) = 0
  rw [hz i,nsmul_zero]

/-- The probe annihilators are exactly the annihilators of the entire
group, including the zero index. Thus any least common multiple of
probe orders is the minimal global exponent, not merely an upper bound. -/
theorem annihilator_iff_test_annihilator
    (ht : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    {ι : Type*} (y : ι → G) (b : G →+ (G →+ A))
    (hsep : ∀ (p : ℕ), p.Prime → ∀ x : G, x ≠ 0 → p • x = 0 →
      ∃ i, b x (y i) ≠ 0) (n : ℕ) :
    (∀ x : G, n • x = 0) ↔ ∀ i, n • y i = 0 := by
  constructor
  · exact fun h i => h (y i)
  · intro h x
    apply separation_from_prime_tests ht y b hsep
    intro i
    rw [map_nsmul]
    change n • b x (y i) = 0
    rw [←map_nsmul,h i,map_zero]

/-- Exact minimal exponent: the lcm of the additive orders of the
probes divides every global annihilator, and itself annihilates. -/
theorem minimal_annihilator_lcm
    (ht : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    {ι : Type*} [Fintype ι] (y : ι → G) (b : G →+ (G →+ A))
    (hsep : ∀ (p : ℕ), p.Prime → ∀ x : G, x ≠ 0 → p • x = 0 →
      ∃ i, b x (y i) ≠ 0) (n : ℕ) :
    (∀ x : G, n • x = 0) ↔
      Finset.univ.lcm (fun i => addOrderOf (y i)) ∣ n := by
  rw [annihilator_iff_test_annihilator ht y b hsep]
  rw [Finset.lcm_dvd_iff]
  simp only [Finset.mem_univ,true_implies,addOrderOf_dvd_iff_nsmul_eq_zero]

/-- A finite separating family on the prime socle gives an explicit
positive uniform annihilator, the product of the orders (or certified
positive annihilators) of the right-hand test elements. -/
theorem annihilator_from_prime_tests
    (ht : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    {ι : Type*} [Fintype ι] (y : ι → G) (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hy : ∀ i, m i • y i = 0)
    (b : G →+ (G →+ A))
    (hsep : ∀ (p : ℕ), p.Prime → ∀ x : G, x ≠ 0 → p • x = 0 →
      ∃ i, b x (y i) ≠ 0) :
    0 < (∏ i, m i) ∧ ∀ x : G, (∏ i, m i) • x = 0 := by
  refine ⟨Finset.prod_pos (fun i _ => hm i),fun x => ?_⟩
  apply separation_from_prime_tests ht y b hsep
  intro i
  have hd : m i ∣ ∏ j, m j := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  obtain ⟨q,hq⟩ := hd
  have hkill : (∏ i,m i) • y i = 0 := by
    rw [hq,mul_nsmul,hy i,nsmul_zero]
  rw [map_nsmul]
  change (∏ i,m i) • b x (y i) = 0
  rw [←map_nsmul,hkill,map_zero]

/-- For actual elliptic Sha no torsion-layer finiteness or global torsion
assumption is added: both have already been proved. Only the prime-order
separation by a finite family of explicit tests remains to be produced. -/
theorem sha_finite_of_prime_pairing_tests
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {ι : Type*} [Fintype ι] (y : ι → sha E)
    (b : sha E →+ (sha E →+ A))
    (hsep : ∀ (p : ℕ), p.Prime → ∀ x : sha E, x ≠ 0 → p • x = 0 →
      ∃ i, b x (y i) ≠ 0) : Finite (sha E) := by
  choose m hm hy using fun i => sha_torsion E (y i)
  obtain ⟨hM,hkill⟩ := annihilator_from_prime_tests (sha_torsion E) y m hm hy b hsep
  letI := finite_sha_layer E _ hM
  exact Finite.of_injective (fun x : sha E => (⟨x,hkill x⟩ : layer (sha E) (∏ i,m i)))
    (fun _ _ h => congrArg Subtype.val h)

open ATK.BSDRefinedFiniteResidual ATK.BSDRefinedFiniteForced
open ATK.BSDShaLayerDimensions ATK.LEGIShaExponentReconstruction
open ATK.BSDInvariantes ATK.LigacaoBSD ATK.L4Base

/-- The faithful refined O7 consumer receives the exact product from
finite prime-socle probes, rather than hypothetical finite Sha. The
analytic cross-product equality remains an independent condition. -/
theorem original_refined_consumer_of_prime_tests
    (h : ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ∃ (Lc : LFunctionContinued E) (r : ℕ) (y : Fin r → sha E)
        (m : Fin r → ℕ) (b : sha E →+ (sha E →+ A)),
        (∀ i, 0 < m i) ∧ (∀ i, m i • y i = 0) ∧
        (∀ (p : ℕ), p.Prime → ∀ x : sha E, x ≠ 0 → p • x = 0 →
          ∃ i, b x (y i) ≠ 0) ∧
        (coefLider Lc).re * (ordemTorsao E : ℝ)^2 =
          finiteArithmeticProduct E (∏ i,m i)) :
    ATK.Conditional.BSD.RefinedOpen modeloCompleto := by
  apply refinedOpen_iff_finite_residual.mpr
  intro E hE
  letI := hE
  obtain ⟨Lc,r,y,m,b,hm,hy,hsep,hcoef⟩ := h E hE
  obtain ⟨hM,hkill⟩ := annihilator_from_prime_tests (sha_torsion E) y m hm hy b hsep
  exact ⟨Lc,_,hM,(sha_annihilator_iff_exact_zero_prime_residual E _ hM).mp hkill,hcoef⟩

/-- A concrete nondegenerate alternating pairing may be identically
zero on a nontrivial prime-order coordinate tested only against its
own torsion layer. Here the modulus is 4 and the prime is 2. -/
def hyperbolicFour (x y : ZMod 4 × ZMod 4) : ZMod 4 :=
  x.1 * y.2 - x.2 * y.1

theorem hyperbolicFour_add_left (x z y : ZMod 4 × ZMod 4) :
    hyperbolicFour (x+z) y = hyperbolicFour x y + hyperbolicFour z y := by
  simp only [hyperbolicFour, Prod.fst_add,Prod.snd_add]
  ring

theorem hyperbolicFour_add_right (x y z : ZMod 4 × ZMod 4) :
    hyperbolicFour x (y+z) = hyperbolicFour x y + hyperbolicFour x z := by
  simp only [hyperbolicFour, Prod.fst_add,Prod.snd_add]
  ring

theorem hyperbolicFour_alternating (x : ZMod 4 × ZMod 4) :
    hyperbolicFour x x = 0 := by simp [hyperbolicFour,mul_comm]

theorem hyperbolicFour_nondegenerate (x : ZMod 4 × ZMod 4)
    (h : ∀ y, hyperbolicFour x y = 0) : x = 0 := by
  have h₁ := h (0,1)
  have h₂ := h (1,0)
  simp [hyperbolicFour] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem hyperbolicFour_layer_degenerate :
    ∃ x : ZMod 4 × ZMod 4, x ≠ 0 ∧ 2 • x = 0 ∧
      ∀ y : ZMod 4 × ZMod 4, 2 • y = 0 → hyperbolicFour x y = 0 := by
  refine ⟨(2,0),by decide,by decide,?_⟩
  intro y hy
  have hy' := congrArg Prod.snd hy
  change (2 : ℕ) • y.2 = 0 at hy'
  simpa [hyperbolicFour,nsmul_eq_mul] using hy'

#print axioms hyperbolicFour_add_left
#print axioms hyperbolicFour_add_right
#print axioms hyperbolicFour_alternating
#print axioms hyperbolicFour_nondegenerate
#print axioms hyperbolicFour_layer_degenerate
#print axioms original_refined_consumer_of_prime_tests
#print axioms nonzero_prime_multiple
#print axioms separation_from_prime_tests
#print axioms annihilator_iff_test_annihilator
#print axioms minimal_annihilator_lcm
#print axioms annihilator_from_prime_tests
#print axioms sha_finite_of_prime_pairing_tests
end ATK.BSDShaFinitePairingTests
