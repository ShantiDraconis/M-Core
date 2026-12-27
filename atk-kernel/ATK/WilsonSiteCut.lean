import ATK.WilsonSiteReflection

/-!
Exact site-cut decomposition on an even periodic lattice of side 2m.
Both boundary time slices are included, with weight 1/2. Every plaquette
contributing to a half-action uses only links in that closed half.
-/
namespace ATK.WilsonSiteCut
open ATK.WilsonSiteReflection ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer
open Finset
variable {d m : ℕ} [NeZero (2*m)] {G : Type*} [Group G]

def time (τ : Fin d) (x : Sitio d (2*m)) : ℕ := (x τ).val

theorem time_lt (τ : Fin d) (x : Sitio d (2*m)) : time τ x < 2*m :=
  ZMod.val_lt _

theorem time_spatial_shift (τ j : Fin d) (hj : j ≠ τ) (x : Sitio d (2*m)) :
    time τ (x + e j) = time τ x := by
  simp [time, e, Ne.symm hj]

theorem time_temporal_shift (τ : Fin d) (x : Sitio d (2*m))
    (h : time τ x < m) : time τ (x + e τ) = time τ x + 1 := by
  have hm : 0 < m := by omega
  have hL : 1 < 2*m := by omega
  letI : Fact (1 < 2*m) := ⟨hL⟩
  simp only [time, Pi.add_apply, e, eq_self, ite_true]
  rw [ZMod.val_add, ZMod.val_one]
  exact Nat.mod_eq_of_lt (by unfold time at h; omega)

theorem space_reflection_time (τ : Fin d) (x : Sitio d (2*m)) :
    time τ (site τ x) = if time τ x = 0 then 0 else 2*m - time τ x := by
  simp only [time, site, eq_self, ite_true, ZMod.neg_val, ZMod.val_eq_zero]

theorem temporal_reflection_time (τ : Fin d) (x : Sitio d (2*m)) :
    time τ (site τ x - e τ) = 2*m - 1 - time τ x := by
  have hL0 : 0 < 2*m := NeZero.pos _
  have hL : 1 < 2*m := by omega
  letI : Fact (1 < 2*m) := ⟨hL⟩
  have hx := ZMod.val_lt (x τ)
  simp only [time, Pi.sub_apply, site, e, eq_self, ite_true]
  rw [show -(x τ) - (1 : ZMod (2*m)) = -(x τ + 1) by abel,
    ZMod.neg_val]
  simp only [← ZMod.val_eq_zero (x τ + 1), ZMod.val_add, ZMod.val_one]
  by_cases h : (x τ).val + 1 < 2*m
  · rw [Nat.mod_eq_of_lt h]
    simp only [Nat.add_eq_zero, one_ne_zero, and_false, ite_false]
    omega
  · have he : (x τ).val + 1 = 2*m := by omega
    rw [he, Nat.mod_self]
    simp
    omega

abbrev Plaq (d m : ℕ) := Sitio d (2*m) × Fin d × Fin d

def flip (τ : Fin d) (p : Plaq d m) : Plaq d m :=
  (base τ p.2.1 p.2.2 p.1, p.2.1, p.2.2)

theorem flip_involution (τ : Fin d) (p : Plaq d m) : flip τ (flip τ p) = p := by
  rcases p with ⟨x,i,j⟩
  simp [flip, base_involution]

def flipEquiv (τ : Fin d) : Plaq d m ≃ Plaq d m where
  toFun := flip τ
  invFun := flip τ
  left_inv := flip_involution τ
  right_inv := flip_involution τ

noncomputable def weight (τ : Fin d) (p : Plaq d m) : ℝ :=
  if p.2.1 = τ ∨ p.2.2 = τ then
    if time τ p.1 < m then 1 else 0
  else if time τ p.1 = 0 ∨ time τ p.1 = m then 1/2
  else if time τ p.1 < m then 1 else 0

theorem weight_complement (τ : Fin d) (p : Plaq d m) :
    weight τ p + weight τ (flip τ p) = 1 := by
  rcases p with ⟨x,i,j⟩
  have hx := time_lt τ x
  have hm : 0 < m := by omega
  by_cases h : i = τ ∨ j = τ
  · simp only [weight, flip, base, h, ite_true, temporal_reflection_time]
    split_ifs <;> norm_num <;> omega
  · simp only [weight, flip, base, h, ite_false, space_reflection_time]
    split_ifs <;> norm_num <;> omega

def closedHalfLink (τ : Fin d) (x : Sitio d (2*m)) (i : Fin d) : Prop :=
  if i = τ then time τ x < m else time τ x ≤ m

/-- Nonzero-weight plaquettes lie wholly in the closed half lattice. -/
theorem plaquette_local (τ : Fin d) (p : Plaq d m)
    (hp : weight τ p ≠ 0) (U V : Elos d (2*m) G)
    (h : ∀ x i, closedHalfLink τ x i → U x i = V x i) :
    plaqueta U p.1 p.2.1 p.2.2 = plaqueta V p.1 p.2.1 p.2.2 := by
  rcases p with ⟨x,i,j⟩
  by_cases hij : i = j
  · subst j
    rw [plaqueta_diag, plaqueta_diag]
  by_cases hi : i = τ
  · subst i
    have hj : j ≠ τ := Ne.symm hij
    have ht : time τ x < m := by
      by_contra hn
      simp [weight, hn] at hp
    have hsp := time_spatial_shift τ j hj x
    have htm := time_temporal_shift τ x ht
    unfold plaqueta
    rw [h x τ (by simp [closedHalfLink, ht]),
        h (x + e τ) j (by simp [closedHalfLink, hj, htm]; omega),
        h (x + e j) τ (by simp [closedHalfLink, hsp, ht]),
        h x j (by simp [closedHalfLink, hj]; omega)]
  · by_cases hj : j = τ
    · subst j
      have ht : time τ x < m := by
        by_contra hn
        simp [weight, hi, hn] at hp
      have hsp := time_spatial_shift τ i hi x
      have htm := time_temporal_shift τ x ht
      unfold plaqueta
      rw [h x i (by simp [closedHalfLink, hi]; omega),
          h (x + e i) τ (by simp [closedHalfLink, hsp, ht]),
          h (x + e τ) i (by simp [closedHalfLink, hi, htm]; omega),
          h x τ (by simp [closedHalfLink, ht])]
    · have ht : time τ x ≤ m := by
        by_contra hn
        have h₀ : time τ x ≠ 0 := by omega
        have h₁ : time τ x ≠ m := by omega
        have h₂ : ¬ time τ x < m := by omega
        simp [weight, hi, hj, h₀, h₁, h₂] at hp
      unfold plaqueta
      rw [h x i (by simp [closedHalfLink, hi, ht]),
          h (x + e i) j (by simp [closedHalfLink, hj, time_spatial_shift τ i hi, ht]),
          h (x + e j) i (by simp [closedHalfLink, hi, time_spatial_shift τ j hj, ht]),
          h x j (by simp [closedHalfLink, hj, ht])]

def term (χ : G → ℝ) (U : Elos d (2*m) G) (p : Plaq d m) : ℝ :=
  1 - χ (plaqueta U p.1 p.2.1 p.2.2)

noncomputable def halfAction (χ : G → ℝ) (τ : Fin d) (U : Elos d (2*m) G) : ℝ :=
  ∑ p : Plaq d m, weight τ p * term χ U p

theorem halfAction_local (χ : G → ℝ) (τ : Fin d) (U V : Elos d (2*m) G)
    (h : ∀ x i, closedHalfLink τ x i → U x i = V x i) :
    halfAction χ τ U = halfAction χ τ V := by
  unfold halfAction
  apply sum_congr rfl
  intro p _
  by_cases hp : weight τ p = 0
  · simp [hp]
  · unfold term
    rw [plaquette_local τ p hp U V h]

theorem term_reflected {χ : G → ℝ} (hχ : Classe χ) (hInv : ∀ g : G, χ g⁻¹ = χ g)
    (τ : Fin d) (U : Elos d (2*m) G) (p : Plaq d m) :
    term χ (links τ U) p = term χ U (flip τ p) := by
  unfold term flip
  rw [trace_plaquette_reflected hχ hInv]

theorem halfAction_reflected {χ : G → ℝ} (hχ : Classe χ) (hInv : ∀ g : G, χ g⁻¹ = χ g)
    (τ : Fin d) (U : Elos d (2*m) G) :
    halfAction χ τ (links τ U) =
      ∑ p : Plaq d m, weight τ (flip τ p) * term χ U p := by
  unfold halfAction
  simp only [term_reflected hχ hInv]
  have h := (flipEquiv (m := m) τ).sum_comp
    (fun p => weight τ (flip τ p) * term χ U p)
  change (∑ p : Plaq d m, weight τ (flip τ (flip τ p)) * term χ U (flip τ p)) = _ at h
  simpa only [flip_involution] using h

theorem wilson_exact_half_split {χ : G → ℝ} (hχ : Classe χ) (hInv : ∀ g : G, χ g⁻¹ = χ g)
    (τ : Fin d) (U : Elos d (2*m) G) :
    wilson χ U = halfAction χ τ U + halfAction χ τ (links τ U) := by
  rw [halfAction_reflected hχ hInv]
  unfold halfAction
  rw [← sum_add_distrib]
  calc
    wilson χ U = ∑ p : Plaq d m, term χ U p := by
      simp [wilson, term, Fintype.sum_prod_type]
    _ = ∑ p : Plaq d m, (weight τ p + weight τ (flip τ p)) * term χ U p := by
      apply sum_congr rfl
      intro p _
      rw [weight_complement, one_mul]
    _ = _ := by simp only [add_mul]

theorem actual_su_exact_half_split {N : Type*} [Fintype N] [DecidableEq N]
    (τ : Fin d) (U : Elos d (2*m) (SU N)) :
    wilson suTrace U = halfAction suTrace τ U + halfAction suTrace τ (links τ U) :=
  wilson_exact_half_split suTrace_class suTrace_inverse τ U

#print axioms time_lt
#print axioms time_spatial_shift
#print axioms time_temporal_shift
#print axioms space_reflection_time
#print axioms temporal_reflection_time
#print axioms flip_involution
#print axioms weight_complement
#print axioms plaquette_local
#print axioms halfAction_local
#print axioms term_reflected
#print axioms halfAction_reflected
#print axioms wilson_exact_half_split
#print axioms actual_su_exact_half_split
end ATK.WilsonSiteCut
