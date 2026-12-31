import ATK.BSDEllipticUniversalDivision20261230
import ATK.BSDEllipticTwoTorsionCardinality20261230
import ATK.FiniteTorsionLayers
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness

/-! Exact multiplicativity of all finite elliptic torsion layers. Universal
divisibility is consumed from the actual geometric multiplication theorem,
not treated as a new assumption for elliptic curves. The exact n² target
reduces to one universal prime-dimension statement, not separate prime tests. -/
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators

namespace ATK.BSDEllipticUniversalTorsionCardinality
open ATK.FiniteTorsionLayers

section Generic
variable (G : Type*) [AddCommGroup G]

/-- Multiplication by n on G[mn], landing in G[m]. -/
def mulLayerMap (m n : ℕ) : layer G (m*n) →+ layer G m where
  toFun x := ⟨n • x.val, by
    change m • (n • x.val) = 0
    rw [←mul_nsmul,Nat.mul_comm n m]
    exact x.property⟩
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

theorem mulLayerMap_surjective {m n : ℕ} (hdiv : ∀ x : G, ∃ y : G, n • y = x) :
    Function.Surjective (mulLayerMap G m n) := by
  intro x
  obtain ⟨y,hy⟩ := hdiv x.val
  refine ⟨⟨y,?_⟩,Subtype.ext hy⟩
  change (m*n) • y = 0
  rw [Nat.mul_comm m n,mul_nsmul,hy]
  exact x.property

/-- The kernel is the actual n-torsion layer, preserving all coordinates. -/
def mulLayerKernelEquiv (m n : ℕ) : (mulLayerMap G m n).ker ≃ layer G n where
  toFun x := ⟨x.val.val,congrArg (fun z : layer G m => z.val) x.property⟩
  invFun x := ⟨⟨x.val, by
    change (m*n) • x.val = 0
    rw [Nat.mul_comm m n,mul_nsmul,show n • x.val = 0 from x.property,nsmul_zero]⟩,
    Subtype.ext x.property⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl

theorem card_mul_layers {m n : ℕ} (hdiv : ∀ x : G, ∃ y : G, n • y = x) :
    Nat.card (layer G (m*n)) = Nat.card (layer G m) * Nat.card (layer G n) := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective (mulLayerMap_surjective G (m:=m) hdiv)
  rw [Nat.card_congr (mulLayerKernelEquiv G m n)] at h
  exact h.symm.trans (Nat.mul_comm _ _)

theorem card_layer_one : Nat.card (layer G 1) = 1 := by
  letI : Unique (layer G 1) :=
    { default := 0
      uniq := fun x => by
        apply Subtype.ext
        change x.val = (0 : G)
        have hx : 1 • x.val = 0 := x.property
        simpa only [one_nsmul] using hx }
  simp

theorem card_pow_layers {p : ℕ} (hdiv : ∀ x : G, ∃ y : G, p • y = x) (k : ℕ) :
    Nat.card (layer G (p^k)) = Nat.card (layer G p)^k := by
  induction k with
  | zero => simp only [pow_zero,card_layer_one G]
  | succ k ih => rw [pow_succ,card_mul_layers G hdiv,ih,pow_succ]

theorem card_product_layers {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hdiv : ∀ i ∈ S, ∀ x : G, ∃ y : G, f i • y = x) :
    Nat.card (layer G (∏ i ∈ S, f i)) = ∏ i ∈ S, Nat.card (layer G (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,card_layer_one G]
  | @insert i S hi ih =>
    have hvi := hdiv i (Finset.mem_insert_self i S)
    have hvS := ih (fun j hj => hdiv j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi]
    rw [Nat.mul_comm (f i), card_mul_layers G hvi, hvS,Nat.mul_comm]

/-- Full factorization formula whenever the individual multiplications are
surjective; the index describes primes symbolically, with no finite cutoff. -/
theorem card_factorization_layers (hdiv : ∀ n : ℕ, n≠0 → ∀ x : G, ∃ y : G, n • y = x)
    {n : ℕ} (hn : n≠0) :
    Nat.card (layer G n) =
      ∏ p ∈ n.factorization.support, Nat.card (layer G p)^(n.factorization p) := by
  have hfac : ∏ p ∈ n.factorization.support, p^(n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hpr (p : ℕ) (hp : p∈n.factorization.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  calc
    Nat.card (layer G n) = Nat.card (layer G (∏ p ∈ n.factorization.support, p^(n.factorization p))) := by rw [hfac]
    _ = ∏ p ∈ n.factorization.support, Nat.card (layer G (p^(n.factorization p))) := by
      apply card_product_layers G
      intro p hp
      exact hdiv _ (pow_ne_zero _ (hpr p hp).ne_zero)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact card_pow_layers G (hdiv p (hpr p hp).ne_zero) _

theorem layer_killed (p : ℕ) (x : layer G p) : p • x = 0 := by
  apply Subtype.ext
  exact x.property

/-- Prime torsion has an intrinsic vector-space rank, without guessing its
dimension. -/
noncomputable def primeRank (p : ℕ) : ℕ :=
  letI := AddCommGroup.zmodModule (layer_killed G p)
  Module.finrank (ZMod p) (layer G p)

theorem card_prime_layer (p : ℕ) (hp : p.Prime) (hf : Finite (layer G p)) :
    Nat.card (layer G p) = p^(primeRank G p) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Finite (layer G p) := hf
  letI : Module (ZMod p) (layer G p) :=
    AddCommGroup.zmodModule (layer_killed G p)
  letI : Fintype (layer G p) := Fintype.ofFinite _
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card]
  have h := Module.card_eq_pow_finrank (K:=ZMod p) (V:=↥(layer G p))
  rw [← Nat.card_eq_fintype_card (α:=ZMod p), Nat.card_zmod] at h
  exact h

end Generic

section Elliptic
open ATK.BSDEllipticGenericX
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable (E : WeierstrassCurve K) [E.IsElliptic]

theorem elliptic_card_mul_layers (m n : ℕ) (hn : n≠0) :
    Nat.card (layer E.toAffine.Point (m*n)) =
      Nat.card (layer E.toAffine.Point m) * Nat.card (layer E.toAffine.Point n) :=
  card_mul_layers E.toAffine.Point (all_n_divisible E n hn)

theorem elliptic_card_pow_layers (p k : ℕ) (hp : p≠0) :
    Nat.card (layer E.toAffine.Point (p^k)) = Nat.card (layer E.toAffine.Point p)^k :=
  card_pow_layers E.toAffine.Point (all_n_divisible E p hp) k

theorem elliptic_card_factorization_layers (n : ℕ) (hn : n≠0) :
    Nat.card (layer E.toAffine.Point n) =
      ∏ p ∈ n.factorization.support, Nat.card (layer E.toAffine.Point p)^(n.factorization p) :=
  card_factorization_layers E.toAffine.Point (all_n_divisible E) hn

theorem elliptic_card_prime_layer (p : ℕ) (hp : p.Prime) :
    Nat.card (layer E.toAffine.Point p) = p^(primeRank E.toAffine.Point p) :=
  card_prime_layer E.toAffine.Point p hp (all_n_torsion_finite E p hp.ne_zero)

/-- One exact symbolic family identity, with the unknown prime dimensions
visible in the formula, not filled by unproved p². -/
theorem elliptic_card_factorization_rank (n : ℕ) (hn : n≠0) :
    Nat.card (layer E.toAffine.Point n) =
      ∏ p ∈ n.factorization.support, p^((primeRank E.toAffine.Point p)*(n.factorization p)) := by
  rw [elliptic_card_factorization_layers E n hn]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  rw [elliptic_card_prime_layer E p hpr,←pow_mul]

/-- The all-n cardinal target is precisely one quantified dimension theorem.
Neither individual-prime examples nor the existing proof at p=2 establish it. -/
theorem card_all_iff_uniform_prime_rank_two :
    (∀ n : ℕ, n≠0 → Nat.card (layer E.toAffine.Point n) = n^2) ↔
      ∀ p : ℕ, p.Prime → primeRank E.toAffine.Point p = 2 := by
  constructor
  · intro h p hp
    have he := h p hp.ne_zero
    rw [elliptic_card_prime_layer E p hp] at he
    exact le_antisymm ((Nat.pow_le_pow_iff_right hp.one_lt).mp he.le)
      ((Nat.pow_le_pow_iff_right hp.one_lt).mp he.ge)
  · intro hr n hn
    rw [elliptic_card_factorization_rank E n hn]
    have hfac : ∏ p ∈ n.factorization.support, p^(n.factorization p) = n :=
      Nat.prod_factorization_pow_eq_self hn
    calc
      (∏ p ∈ n.factorization.support, p^((primeRank E.toAffine.Point p)*(n.factorization p))) =
          ∏ p ∈ n.factorization.support, (p^(n.factorization p))^2 := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
        rw [hr p hpr, Nat.mul_comm 2, pow_mul]
      _ = (∏ p ∈ n.factorization.support, p^(n.factorization p))^2 := by
        rw [Finset.prod_pow]
      _ = n^2 := by rw [hfac]

/-- All actual n-division fibers have exactly the symbolic n-torsion cardinal;
this equality itself does not identify the cardinal with n². -/
theorem elliptic_card_division_fiber (n : ℕ) (hn : n≠0) (P : E.toAffine.Point) :
    Finite {Q : E.toAffine.Point // n • Q=P} ∧
      Nat.card {Q : E.toAffine.Point // n • Q=P} = Nat.card (layer E.toAffine.Point n) := by
  obtain ⟨Q,hQ⟩ := all_n_divisible E n hn P
  let e := ATK.BSDEllipticTwoTorsionCardinality.fiberEquivLayer E.toAffine.Point n P Q hQ
  letI : Finite (layer E.toAffine.Point n) := all_n_torsion_finite E n hn
  exact ⟨Finite.of_injective e e.injective, Nat.card_congr e⟩

end Elliptic

set_option pp.fullNames true
#print axioms mulLayerMap_surjective
#print axioms mulLayerKernelEquiv
#print axioms card_mul_layers
#print axioms card_layer_one
#print axioms card_pow_layers
#print axioms card_product_layers
#print axioms card_factorization_layers
#print axioms layer_killed
#print axioms card_prime_layer
#print axioms elliptic_card_mul_layers
#print axioms elliptic_card_pow_layers
#print axioms elliptic_card_factorization_layers
#print axioms elliptic_card_prime_layer
#print axioms elliptic_card_factorization_rank
#print axioms card_all_iff_uniform_prime_rank_two
#print axioms elliptic_card_division_fiber
end ATK.BSDEllipticUniversalTorsionCardinality
