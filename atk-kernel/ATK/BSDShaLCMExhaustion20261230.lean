import ATK.FiniteTorsionLayers
import ATK.BSDShaFiniteLayers
import ATK.BSDShaTorsion

/-! The lcm-exhaustion of a torsion additive commutative group. Every layer
is a subgroup, and a strict increase of finite layers multiplies its cardinal
by at least two. A bounded number of strict increases is equivalent to eventual
stability; no finiteness of the ambient group or uniform exponent is assumed. -/

namespace ATK.BSDShaLCMExhaustion
open ATK.FiniteTorsionLayers
open Field Classical

/-- The exact lcm of 1,…,k (including the empty lcm). -/
def scale : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.lcm (scale k) (k+1)

theorem scale_pos (k : ℕ) : 0 < scale k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.lcm_pos ih (Nat.succ_pos k)

/-- Least common multiple, characterized by its divisibility universal property. -/
theorem scale_dvd_iff (k n : ℕ) :
    scale k ∣ n ↔ ∀ m : ℕ, 0 < m → m ≤ k → m ∣ n := by
  induction k with
  | zero =>
    constructor
    · intro _ m hm hmk
      omega
    · intro _
      exact one_dvd _
  | succ k ih =>
    rw [scale, Nat.lcm_dvd_iff, ih]
    constructor
    · rintro ⟨h₁,h₂⟩ m hm hmk
      by_cases heq : m = k+1
      · simpa only [heq] using h₂
      · exact h₁ m hm (by omega)
    · intro h
      exact ⟨fun m hm hmk => h m hm (by omega),
        h (k+1) (Nat.succ_pos k) le_rfl⟩

theorem dvd_scale {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k) : m ∣ scale k :=
  (scale_dvd_iff k (scale k)).mp (dvd_refl _) m hm hmk

theorem scale_dvd_of_le {i j : ℕ} (h : i ≤ j) : scale i ∣ scale j :=
  (scale_dvd_iff i (scale j)).mpr (fun _ hm hmi => dvd_scale hm (hmi.trans h))

variable (G : Type*) [AddCommGroup G]

abbrev L (k : ℕ) : AddSubgroup G := layer G (scale k)

noncomputable def B (k : ℕ) : ℕ := Nat.card (L G k)

/-- A multiple annihilator gives inclusion, irrespective of ambient finiteness. -/
theorem layer_le_of_dvd {m n : ℕ} (h : m ∣ n) : layer G m ≤ layer G n := by
  intro x hx
  change m • x = 0 at hx
  change n • x = 0
  obtain ⟨d,hd⟩ := h
  rw [hd,mul_nsmul,hx,nsmul_zero]

theorem L_mono : Monotone (L G) := fun _ _ hij => layer_le_of_dvd G (scale_dvd_of_le hij)

theorem covered (ht : ∀ x : G, ∃ m : ℕ, 0 < m ∧ m • x = 0) (x : G) :
    ∃ k, x ∈ L G k := by
  obtain ⟨m,hm,hx⟩ := ht x
  exact ⟨m,layer_le_of_dvd G (dvd_scale hm le_rfl) hx⟩

/-- Only the successive finite layers are needed. -/
theorem finite_layers_of_prime_layers
    (hp : ∀ p : ℕ, p.Prime → Finite (layer G p)) :
    ∀ k : ℕ, Finite (L G k) := fun k =>
  finite_positive_layer_of_prime_layers G hp (scale k) (scale_pos k)

theorem B_zero : B G 0 = 1 := by
  letI : Unique (L G 0) :=
    { default := 0
      uniq := fun x => by
        apply Subtype.ext
        change x.val = (0 : G)
        have hx : 1 • x.val = 0 := x.property
        simpa only [one_nsmul] using hx }
  simp [B]

/-- Forced plateau whenever the next integer already divides the lcm.
In particular, even the exact equalities B₀=B₁ and B₅=B₆ say nothing
about eventual stabilization. -/
theorem B_plateau {k : ℕ} (h : k+1 ∣ scale k) : B G (k+1) = B G k := by
  have he : scale (k+1) = scale k := Nat.lcm_eq_left h
  change Nat.card (layer G (scale (k+1))) = Nat.card (layer G (scale k))
  rw [he]

theorem B_initial_plateau : B G 1 = B G 0 :=
  B_plateau G (by decide : 1 ∣ scale 0)

theorem B_six_plateau : B G 6 = B G 5 :=
  B_plateau G (by decide : 6 ∣ scale 5)

theorem B_pos (hf : ∀ k : ℕ, Finite (L G k)) (k : ℕ) : 0 < B G k := by
  letI : Finite (L G k) := hf k
  exact Nat.card_pos

/-- Exact relative-index identity, including its quotient factor. -/
theorem B_index_identity {i j : ℕ} (h : i ≤ j) :
    (L G i).relIndex (L G j) * B G i = B G j := by
  have hc := (L G i).relIndex_mul_card (L G j)
  rw [inf_eq_left.mpr (L_mono G h)] at hc
  exact hc

theorem B_dvd {i j : ℕ} (h : i ≤ j) : B G i ∣ B G j := by
  refine ⟨(L G i).relIndex (L G j), ?_⟩
  exact (B_index_identity G h).symm.trans (Nat.mul_comm _ _)

theorem B_mono (hf : ∀ k : ℕ, Finite (L G k)) : Monotone (B G) :=
  fun _ j hij => Nat.le_of_dvd (B_pos G hf j) (B_dvd G hij)

/-- If an increase is strict then its exact quotient is at least two. -/
theorem strict_B_doubles {k : ℕ} (h : B G k < B G (k+1)) :
    B G k * 2 ≤ B G (k+1) := by
  obtain ⟨d,hd⟩ := B_dvd G (Nat.le_succ k)
  have hd₂ : 2 ≤ d := by
    by_contra hn
    have hd₁ : d ≤ 1 := by omega
    have hn' := Nat.mul_le_mul_left (B G k) hd₁
    simp only [Nat.mul_one] at hn'
    rw [hd] at h
    omega
  rw [hd]
  exact Nat.mul_le_mul_left _ hd₂

/-- Count strict increases of B, starting from k=0; all comparisons exact. -/
noncomputable def J : ℕ → ℕ
  | 0 => 0
  | k+1 => J k + (if B G k < B G (k+1) then 1 else 0)

theorem J_mono : Monotone (J G) := by
  intro i j hij
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  try clear hij
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,J]
    exact ih.trans (Nat.le_add_right _ _)

/-- Exponential lower bound in the exact number of strict jumps. -/
theorem two_pow_J_le_B (hf : ∀ k : ℕ, Finite (L G k)) (k : ℕ) :
    2 ^ J G k ≤ B G k := by
  induction k with
  | zero => simp [J,B_zero]
  | succ k ih =>
    rw [J]
    by_cases h : B G k < B G (k+1)
    · rw [ite_eq_left h,pow_succ]
      exact (Nat.mul_le_mul_right 2 ih).trans (strict_B_doubles G h)
    · rw [ite_eq_right h,Nat.add_zero]
      exact ih.trans (B_mono G hf (Nat.le_succ k))

/-- Elementary exact stabilization criterion for bounded integer monotone sequences. -/
theorem nat_monotone_stabilizes (f : ℕ → ℕ) (mono : Monotone f) (M : ℕ)
    (bound : ∀ k : ℕ, f k ≤ M) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → f k = f K := by
  induction M with
  | zero => exact ⟨0,fun k _ => by have := bound k; have := bound 0; omega⟩
  | succ M ih =>
    by_cases he : ∃ K, f K = M+1
    · obtain ⟨K,hK⟩ := he
      refine ⟨K,fun k hk => ?_⟩
      have h₁ := mono hk
      have h₂ := bound k
      omega
    · apply ih
      intro k
      have hne : f k ≠ M+1 := fun h => he ⟨k,h⟩
      have := bound k
      omega

/-- The eventual value is the actual cardinal of the entire group, not a
rounded limit or independent unknown. -/
theorem B_eq_card_of_top {k : ℕ} (h : L G k = ⊤) : B G k = Nat.card G := by
  let e : L G k ≃ G :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, by rw [h]; trivial⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- From a uniform cardinality bound, obtain an actual attained level K
and exact eventual cardinality; scale K is a global positive annihilator. -/
theorem uniform_B_yields_exact_termination
    (ht : ∀ x : G, ∃ m : ℕ, 0 < m ∧ m • x = 0)
    (hf : ∀ k : ℕ, Finite (L G k)) (M : ℕ) (hM : ∀ k, B G k ≤ M) :
    Finite G ∧ Nat.card G ≤ M ∧ ∃ K : ℕ, L G K = ⊤ ∧
      (∀ k, K ≤ k → B G k = Nat.card G) ∧
      0 < scale K ∧ (∀ x : G, scale K • x = 0) := by
  obtain ⟨hF,hcard,K,hK⟩ := ATK.BSDShaFiniteLayers.finite_of_bounded_exhaustion
    (fun k => (L G k : Set G)) (fun _ _ h => L_mono G h)
    (covered G ht) M hf hM
  have htop : L G K = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ (L G K : Set G) := by rw [hK]; trivial
    exact hx
  refine ⟨hF,hcard,K,htop,?_,scale_pos K,?_⟩
  · intro k hk
    apply B_eq_card_of_top G
    apply top_unique
    simpa only [htop] using L_mono G hk
  · intro x
    have hx : x ∈ L G K := by rw [htop]; trivial
    exact hx

/-- Uniform layer-cardinality bound is equivalent to finiteness, given torsion
and per-layer finiteness. The reverse direction does not infer finiteness from
one isolated equal step of the sequence. -/
theorem finite_iff_uniform_B
    (ht : ∀ x : G, ∃ m : ℕ, 0 < m ∧ m • x = 0)
    (hf : ∀ k : ℕ, Finite (L G k)) :
    Finite G ↔ ∃ M : ℕ, ∀ k, B G k ≤ M := by
  constructor
  · intro h
    letI : Finite G := h
    exact ⟨Nat.card G,fun k => Nat.card_le_card_of_injective
      (fun x : L G k => x.val) Subtype.val_injective⟩
  · rintro ⟨M,hM⟩
    exact (ATK.BSDShaFiniteLayers.finite_of_bounded_exhaustion
      (fun k => (L G k : Set G)) (fun _ _ h => L_mono G h)
      (covered G ht) M hf hM).1

theorem finite_iff_eventual_constancy_B
    (ht : ∀ x : G, ∃ m : ℕ, 0 < m ∧ m • x = 0)
    (hf : ∀ k : ℕ, Finite (L G k)) :
    Finite G ↔ ∃ K : ℕ, ∀ k, K ≤ k → B G k = B G K := by
  constructor
  · intro h
    obtain ⟨M,hM⟩ := (finite_iff_uniform_B G ht hf).mp h
    exact nat_monotone_stabilizes (B G) (B_mono G hf) M hM
  · rintro ⟨K,hK⟩
    apply (finite_iff_uniform_B G ht hf).mpr
    refine ⟨B G K,fun k => ?_⟩
    rcases le_total k K with h|h
    · exact B_mono G hf h
    · exact (hK k h).le

private theorem n_le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h : 0 < (2 : ℕ)^n := pow_pos (by decide) _
    omega

/-- A uniform bound on the number of strict layer jumps is exactly another
form of the finiteness obstruction. No bound is asserted for genuine Sha. -/
theorem finite_iff_uniform_J
    (ht : ∀ x : G, ∃ m : ℕ, 0 < m ∧ m • x = 0)
    (hf : ∀ k : ℕ, Finite (L G k)) :
    Finite G ↔ ∃ N : ℕ, ∀ k, J G k ≤ N := by
  constructor
  · intro h
    obtain ⟨M,hM⟩ := (finite_iff_uniform_B G ht hf).mp h
    exact ⟨M,fun k => (n_le_two_pow _).trans ((two_pow_J_le_B G hf k).trans (hM k))⟩
  · rintro ⟨N,hN⟩
    obtain ⟨K,hK⟩ := nat_monotone_stabilizes (J G) (J_mono G) N hN
    have hstep (k : ℕ) (hk : K ≤ k) : B G (k+1) = B G k := by
      have h := hK (k+1) (hk.trans (Nat.le_succ k))
      rw [J,hK k hk] at h
      by_cases hlt : B G k < B G (k+1)
      · simp only [ite_eq_left hlt] at h
        omega
      · exact le_antisymm (Nat.le_of_not_gt hlt) (B_mono G hf (Nat.le_succ k))
    apply (finite_iff_eventual_constancy_B G ht hf).mpr
    refine ⟨K,fun k hk => ?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    try clear hk
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ,hstep (K+d) (by omega),ih]

/-- Finiteness is equivalent to stabilization of the actual subgroup chain. -/
theorem finite_iff_eventual_constancy_L
    (ht : ∀ x : G, ∃ m : ℕ, 0 < m ∧ m • x = 0)
    (hf : ∀ k : ℕ, Finite (L G k)) :
    Finite G ↔ ∃ K : ℕ, ∀ k, K ≤ k → L G k = L G K := by
  constructor
  · intro h
    letI : Finite G := h
    have hh : 0 < Nat.card G := Nat.card_pos
    have htop : L G (Nat.card G) = ⊤ := by
      apply top_unique
      intro x _
      exact layer_le_of_dvd G (dvd_scale hh le_rfl)
        (show x ∈ layer G (Nat.card G) from card_nsmul_eq_zero')
    refine ⟨Nat.card G,fun k hk => ?_⟩
    rw [htop]
    apply top_unique
    exact htop ▸ L_mono G hk
  · rintro ⟨K,hK⟩
    apply (finite_iff_eventual_constancy_B G ht hf).mpr
    refine ⟨K,fun k hk => ?_⟩
    simp only [B,hK k hk]

open ATK.BSDRefinada
/-- Genuine Sha is torsion by the already proved cocycle theorem. Its prime
torsion layers remain assumptions until supplied by actual Selmer finiteness. -/
theorem sha_finite_iff_uniform_J (E : WeierstrassCurve ℚ)
    (hp : ∀ p : ℕ, p.Prime → Finite {a : sha E // p • a = 0}) :
    Finite (sha E) ↔ ∃ N : ℕ, ∀ k, J (sha E) k ≤ N :=
  finite_iff_uniform_J (sha E) (ATK.BSDShaTorsion.sha_torsion E)
    (finite_layers_of_prime_layers (sha E) hp)

theorem sha_finite_iff_uniform_B (E : WeierstrassCurve ℚ)
    (hp : ∀ p : ℕ, p.Prime → Finite {a : sha E // p • a = 0}) :
    Finite (sha E) ↔ ∃ M : ℕ, ∀ k, B (sha E) k ≤ M :=
  finite_iff_uniform_B (sha E) (ATK.BSDShaTorsion.sha_torsion E)
    (finite_layers_of_prime_layers (sha E) hp)

set_option pp.fullNames true
#print axioms scale_pos
#print axioms scale_dvd_iff
#print axioms dvd_scale
#print axioms scale_dvd_of_le
#print axioms layer_le_of_dvd
#print axioms L_mono
#print axioms covered
#print axioms finite_layers_of_prime_layers
#print axioms B_zero
#print axioms B_plateau
#print axioms B_initial_plateau
#print axioms B_six_plateau
#print axioms B_pos
#print axioms B_index_identity
#print axioms B_dvd
#print axioms B_mono
#print axioms strict_B_doubles
#print axioms J_mono
#print axioms two_pow_J_le_B
#print axioms nat_monotone_stabilizes
#print axioms B_eq_card_of_top
#print axioms uniform_B_yields_exact_termination
#print axioms finite_iff_uniform_B
#print axioms finite_iff_eventual_constancy_B
#print axioms n_le_two_pow
#print axioms finite_iff_uniform_J
#print axioms finite_iff_eventual_constancy_L
#print axioms sha_finite_iff_uniform_J
#print axioms sha_finite_iff_uniform_B
end ATK.BSDShaLCMExhaustion
