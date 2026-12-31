import ATK.WilsonIntegralKernel

/-!
Site reflection of the original periodic Wilson lattice. Reflection reverses
temporal links and leaves spatial links oriented positively. The proof is
for all periods and dimensions; it does not yet assert reflection positivity.
-/
namespace ATK.WilsonSiteReflection
open ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer ATK.WilsonIntegralKernel
open Finset

variable {d L : ℕ} [NeZero L] {G : Type*} [Group G]

def site (τ : Fin d) (x : Sitio d L) : Sitio d L :=
  fun i => if i = τ then -x i else x i

theorem site_involution (τ : Fin d) (x : Sitio d L) :
    site τ (site τ x) = x := by
  funext i
  by_cases h : i = τ <;> simp [site, h]

theorem site_add_space (τ j : Fin d) (hj : j ≠ τ) (x : Sitio d L) :
    site τ (x + e j) = site τ x + e j := by
  funext i
  by_cases hi : i = τ
  · subst i
    simp [site, e, Ne.symm hj]
  · simp [site, hi]

theorem site_add_time (τ : Fin d) (x : Sitio d L) :
    site τ (x + e τ) = site τ x - e τ := by
  funext i
  by_cases hi : i = τ <;> simp [site, e, hi, sub_eq_add_neg, add_comm]

theorem site_sub_time (τ : Fin d) (x : Sitio d L) :
    site τ (x - e τ) = site τ x + e τ := by
  funext i
  by_cases hi : i = τ <;> simp [site, e, hi, sub_eq_add_neg, add_comm]

def links (τ : Fin d) (U : Elos d L G) : Elos d L G :=
  fun x i => if i = τ then (U (site τ x - e τ) i)⁻¹ else U (site τ x) i

theorem links_involution (τ : Fin d) (U : Elos d L G) :
    links τ (links τ U) = U := by
  funext x i
  by_cases hi : i = τ
  · subst i
    simp [links, site_sub_time, site_involution]
  · simp [links, hi, site_involution]

theorem plaquette_swap (U : Elos d L G) (x : Sitio d L) (i j : Fin d) :
    plaqueta U x j i = (plaqueta U x i j)⁻¹ := by
  simp only [plaqueta, mul_inv_rev, inv_inv]
  group

theorem spatial_plaquette (τ i j : Fin d) (hi : i ≠ τ) (hj : j ≠ τ)
    (U : Elos d L G) (x : Sitio d L) :
    plaqueta (links τ U) x i j = plaqueta U (site τ x) i j := by
  simp [plaqueta, links, hi, hj, site_add_space τ i hi, site_add_space τ j hj]

theorem temporal_plaquette (τ j : Fin d) (hj : j ≠ τ)
    (U : Elos d L G) (x : Sitio d L) :
    plaqueta (links τ U) x τ j =
      (U (site τ x - e τ) τ)⁻¹ *
        (plaqueta U (site τ x - e τ) τ j)⁻¹ *
        U (site τ x - e τ) τ := by
  have h₁ : site τ x - e τ + e τ = site τ x := sub_add_cancel _ _
  have h₂ : site τ x + e j - e τ = site τ x - e τ + e j := by abel
  simp only [plaqueta, links, ite_true, if_neg hj, site_add_time,
    site_add_space τ j hj, h₁, h₂, inv_inv, mul_inv_rev, true_iff, eq_self, ite_true]
  group

def base (τ i j : Fin d) (x : Sitio d L) : Sitio d L :=
  if i = τ ∨ j = τ then site τ x - e τ else site τ x

theorem base_involution (τ i j : Fin d) (x : Sitio d L) :
    base τ i j (base τ i j x) = x := by
  by_cases h : i = τ ∨ j = τ
  · simp [base, h, site_sub_time, site_involution]
  · simp [base, h, site_involution]

def baseEquiv (τ i j : Fin d) : Sitio d L ≃ Sitio d L where
  toFun := base τ i j
  invFun := base τ i j
  left_inv := base_involution τ i j
  right_inv := base_involution τ i j

theorem trace_plaquette_reflected {χ : G → ℝ} (hχ : Classe χ)
    (hInv : ∀ g : G, χ g⁻¹ = χ g)
    (τ i j : Fin d) (U : Elos d L G) (x : Sitio d L) :
    χ (plaqueta (links τ U) x i j) = χ (plaqueta U (base τ i j x) i j) := by
  by_cases hi : i = τ
  · subst i
    by_cases hj : j = τ
    · subst j
      simp [plaqueta_diag]
    · rw [temporal_plaquette τ j hj U x]
      have hc := hχ ((U (site τ x - e τ) τ)⁻¹)
        ((plaqueta U (site τ x - e τ) τ j)⁻¹)
      simp only [inv_inv, hInv] at hc
      rw [hc]
      simp [base]
  · by_cases hj : j = τ
    · subst j
      rw [plaquette_swap (links τ U) x τ i, hInv,
        temporal_plaquette τ i hi U x]
      have hc := hχ ((U (site τ x - e τ) τ)⁻¹)
        ((plaqueta U (site τ x - e τ) τ i)⁻¹)
      simp only [inv_inv, hInv] at hc
      rw [hc]
      rw [show base τ i τ x = site τ x - e τ by simp [base]]
      rw [plaquette_swap U _ τ i, hInv]
    · rw [spatial_plaquette τ i j hi hj]
      simp [base, hi, hj]

theorem wilson_site_reflection {χ : G → ℝ} (hχ : Classe χ)
    (hInv : ∀ g : G, χ g⁻¹ = χ g) (τ : Fin d) (U : Elos d L G) :
    wilson χ (links τ U) = wilson χ U := by
  classical
  unfold wilson
  calc
    (∑ x : Sitio d L, ∑ i : Fin d, ∑ j : Fin d,
        (1 - χ (plaqueta (links τ U) x i j))) =
      ∑ x : Sitio d L, ∑ i : Fin d, ∑ j : Fin d,
        (1 - χ (plaqueta U (base τ i j x) i j)) := by
          apply sum_congr rfl
          intro x _
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          rw [trace_plaquette_reflected hχ hInv]
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ x : Sitio d L,
        (1 - χ (plaqueta U (base τ i j x) i j)) := by
          rw [sum_comm]
          apply sum_congr rfl
          intro i _
          rw [sum_comm]
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ x : Sitio d L,
        (1 - χ (plaqueta U x i j)) := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          exact (baseEquiv (L := L) τ i j).sum_comp (fun x => 1 - χ (plaqueta U x i j))
    _ = ∑ x : Sitio d L, ∑ i : Fin d, ∑ j : Fin d,
        (1 - χ (plaqueta U x i j)) := by
          symm
          rw [sum_comm]
          apply sum_congr rfl
          intro i _
          rw [sum_comm]

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem suTrace_inverse (g : SU N) : suTrace g⁻¹ = suTrace g := by
  have h₁ := actual_su_dot_kernel (N := N) 1 g
  have h₂ := actual_su_dot_kernel (N := N) g 1
  simp only [one_mul, inv_one, mul_one] at h₁ h₂
  rw [← h₁, ← h₂]
  unfold dotKernel
  apply sum_congr rfl
  intro k _
  ring

theorem actual_su_site_reflection (τ : Fin d) (U : Elos d L (SU N)) :
    wilson suTrace (links τ U) = wilson suTrace U :=
  wilson_site_reflection suTrace_class suTrace_inverse τ U

#print axioms site_involution
#print axioms site_add_space
#print axioms site_add_time
#print axioms site_sub_time
#print axioms links_involution
#print axioms plaquette_swap
#print axioms spatial_plaquette
#print axioms temporal_plaquette
#print axioms base_involution
#print axioms trace_plaquette_reflected
#print axioms wilson_site_reflection
#print axioms suTrace_inverse
#print axioms actual_su_site_reflection
end ATK.WilsonSiteReflection
