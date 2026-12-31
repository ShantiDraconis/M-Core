import ATK.BDSquarefreeJumpFloor20261231
import Mathlib.Data.Nat.Sqrt

namespace ATK.BDMobiusArithmetic

/-- Exact count of multiples of d among shifted indices in [a,b). -/
theorem interval_shifted_multiples (a b d : ℕ) (hab : a≤b) :
    ((Finset.Ico a b).filter (fun k => d∣k+1)).card = b/d-a/d := by
  classical
  have h (n : ℕ) :
      (∑ k ∈ Finset.range n, if d∣k+1 then (1:ℕ) else 0) = n/d := by
    rw [← Finset.sum_filter]
    simpa using Nat.card_multiples n d
  have he := h b
  rw [← Finset.sum_range_add_sum_Ico _ hab,h a,← Finset.sum_filter] at he
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at he
  omega

/-- An interval count differs from its real quotient by at most one. -/
theorem interval_shifted_multiples_le (a b d : ℕ) (hab : a≤b) (hd : 0<d) :
    (((Finset.Ico a b).filter (fun k => d∣k+1)).card:ℝ) ≤
      ((b:ℝ)-(a:ℝ))/(d:ℝ)+1 := by
  rw [interval_shifted_multiples a b d hab, Nat.cast_sub (Nat.div_le_div_right hab)]
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hb : ((b/d:ℕ):ℝ) ≤ (b:ℝ)/(d:ℝ) := Nat.cast_div_le
  have he := Nat.div_add_mod a d
  have hr : ((a%d:ℕ):ℝ)<d := by exact_mod_cast Nat.mod_lt a hd
  have he' : (d:ℝ)*((a/d:ℕ):ℝ)+((a%d:ℕ):ℝ) = a := by exact_mod_cast he
  have ha : (a:ℝ)/(d:ℝ) ≤ ((a/d:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ hd').2
    nlinarith
  rw [sub_div]
  linarith

/-- Elementary inverse square estimate with its complete finite
telescoping remainder, starting at d=2. -/
theorem inverse_square_interval_tail (m : ℕ) :
    (∑ d ∈ Finset.Ico 2 (m+3), 1/(d:ℝ)^2) ≤
      3/4-1/((m:ℝ)+2) := by
  induction m with
  | zero => norm_num [Nat.Ico_succ_singleton]
  | succ m ih =>
    rw [show m+1+3 = m+3+1 by omega, Finset.sum_Ico_succ_top (by omega : 2≤m+3)]
    push_cast
    have hm : (0:ℝ)<(m:ℝ)+2 := by positivity
    have hm' : (0:ℝ)<(m:ℝ)+3 := by positivity
    have hh : 1/((m:ℝ)+3)^2 ≤ 1/((m:ℝ)+2)-1/((m:ℝ)+3) := by
      have hden : 0<((m:ℝ)+3)^2 := by positivity
      apply (div_le_iff₀ hden).2
      have he : (1/((m:ℝ)+2)-1/((m:ℝ)+3))*((m:ℝ)+3)^2 =
        ((m:ℝ)+3)/((m:ℝ)+2) := by
        field_simp
        ring
      rw [he]
      exact (le_div_iff₀ hm).2 (by linarith)
    rw [show (m:ℝ)+1+2=(m:ℝ)+3 by ring]
    linarith

theorem inverse_square_interval_le (D : ℕ) (hD : 2≤D) :
    (∑ d ∈ Finset.Ico 2 (D+1), 1/(d:ℝ)^2) ≤ 3/4 := by
  have h := inverse_square_interval_tail (D-2)
  rw [show D-2+3=D+1 by omega] at h
  exact h.trans (sub_le_self _ (by positivity))

/-- Every non-squarefree shifted index in the block belongs to the
finite union of multiple sets of d² (2≤d≤√(2a)). -/
theorem bad_squarefree_subset (a : ℕ) :
    ((Finset.Ico a (2*a-1)).filter (fun k => ¬Squarefree (k+1))) ⊆
      (Finset.Ico 2 (Nat.sqrt (2*a)+1)).biUnion
        (fun d => (Finset.Ico a (2*a-1)).filter (fun k => d*d∣k+1)) := by
  classical
  intro k hk
  have h := Finset.mem_filter.mp hk
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push_neg at h
  obtain ⟨d,hd,hd2⟩ := h.2
  have hkm := Finset.mem_Ico.mp h.1
  have hle : d*d≤2*a := (Nat.le_of_dvd (by omega) hd2).trans (by omega)
  have hdle := Nat.le_sqrt.mpr hle
  exact Finset.mem_biUnion.mpr
    ⟨d,Finset.mem_Ico.mpr ⟨hd.two_le,by omega⟩,Finset.mem_filter.mpr ⟨h.1,hd2⟩⟩

/-- Quantitative finite density: at most 3a/4+√(2a) non-squarefree
indices in the first omitted jump block. No external asymptotic
density estimate is required. -/
theorem bad_squarefree_count_le (a : ℕ) (ha : 2≤a) :
    (((Finset.Ico a (2*a-1)).filter (fun k => ¬Squarefree (k+1))).card:ℝ) ≤
      (3/4)*(a:ℝ)+(Nat.sqrt (2*a):ℝ) := by
  classical
  let D := Nat.sqrt (2*a)
  let s := Finset.Ico 2 (D+1)
  let f : ℕ → Finset ℕ := fun d => (Finset.Ico a (2*a-1)).filter (fun k => d*d∣k+1)
  have hd : 2≤D := Nat.le_sqrt.mpr (by omega)
  have hcard : (((Finset.Ico a (2*a-1)).filter (fun k => ¬Squarefree (k+1))).card:ℝ) ≤
      ∑ d ∈ s, ((f d).card:ℝ) := by
    have h := (Finset.card_le_card (bad_squarefree_subset a)).trans Finset.card_biUnion_le
    exact_mod_cast h
  have hpoint (d : ℕ) (hds : d∈s) : ((f d).card:ℝ) ≤ (a:ℝ)*(1/(d:ℝ)^2)+1 := by
    have hd' := (Finset.mem_Ico.mp hds).1
    have h := interval_shifted_multiples_le a (2*a-1) (d*d) (by omega) (by positivity)
    change ((f d).card:ℝ) ≤ _ at h
    rw [Nat.cast_sub (by omega : 1≤2*a)] at h
    push_cast at h
    have hdd : (0:ℝ)<(d:ℝ)*(d:ℝ) := by positivity
    have hq : ((2*(a:ℝ)-1)-(a:ℝ))/((d:ℝ)*(d:ℝ)) ≤ (a:ℝ)*(1/(d:ℝ)^2) := by
      rw [pow_two,mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hdd.le
    linarith
  have hs := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hs
  have hsum : (∑ d ∈ s, 1/(d:ℝ)^2) ≤ 3/4 := inverse_square_interval_le D hd
  have hlen : (s.card:ℝ)≤D := by
    have he : s.card = D+1-2 := by simp [s,Nat.card_Ico]
    rw [he]
    exact_mod_cast (show D+1-2≤D by omega)
  have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0≤(a:ℝ))
  linarith

/-- For a≥256, √(2a) is at most a/8. -/
theorem sqrt_two_mul_le_eighth (a : ℕ) (ha : 256≤a) :
    (Nat.sqrt (2*a):ℝ)≤(a:ℝ)/8 := by
  have hsq : (Nat.sqrt (2*a):ℝ)^2 ≤ 2*(a:ℝ) := by
    exact_mod_cast (show (Nat.sqrt (2*a))^2≤2*a from Nat.le_sqrt'.mp le_rfl)
  have ha' : (256:ℝ)≤a := by exact_mod_cast ha
  by_contra! hc
  have hm := (sq_lt_sq₀ (by positivity : 0≤(a:ℝ)/8)
    (by positivity : 0≤(Nat.sqrt (2*a):ℝ))).2 hc
  nlinarith [mul_nonneg (sub_nonneg.mpr ha') (show 0≤(a:ℝ) by positivity)]

/-- Explicit finite-count lower bound retains the square-root boundary
term and the endpoint loss, rather than asserting a density limit. -/
theorem firstBlockJumpMass_density_exact_bound (N : ℕ) (hN : 1≤N) :
    ((N:ℝ)+1)/4-(Nat.sqrt (2*(N+1)):ℝ)-1 ≤ firstBlockJumpMass N := by
  classical
  let a := N+1
  have hbad := bad_squarefree_count_le a (by change 2≤N+1; omega)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.Ico a (2*a-1)) (p := fun k => Squarefree (k+1))
  have hlen : ((Finset.Ico a (2*a-1)).card:ℝ)=(a:ℝ)-1 := by
    rw [Nat.card_Ico]
    have he : 2*a-1-a=a-1 := by omega
    rw [he,Nat.cast_sub (by omega : 1≤a)]
    norm_num
  have hpart' : (((Finset.Ico a (2*a-1)).filter (fun k => Squarefree (k+1))).card:ℝ)+
    (((Finset.Ico a (2*a-1)).filter (fun k => ¬Squarefree (k+1))).card:ℝ)=
      (a:ℝ)-1 := by
    rw [← Nat.cast_add,hpart,hlen]
  rw [firstBlockJumpMass_count]
  have ha_cast : (a:ℝ)=(N:ℝ)+1 := by dsimp [a]; push_cast; ring
  rw [← ha_cast]
  change (a:ℝ)/4-(Nat.sqrt (2*a):ℝ)-1≤ _
  linarith

theorem native_squarefree_explicit_floor (N : ℕ) (hN : 1≤N) (v w : ℝ) :
    (((N:ℝ)+1)/4-(Nat.sqrt (2*(N+1)):ℝ)-1)/(16*((N:ℝ)+1)^2) ≤
      ATK.Conditional.Riemann.residualSq (4*(N+1)) (threeCoeff N v w) := by
  exact (div_le_div_of_nonneg_right (firstBlockJumpMass_density_exact_bound N hN)
    (by positivity)).trans (native_jump_mass_floor N v w)

theorem firstBlockJumpMass_density (N : ℕ) (hN : 256≤N+1) :
    ((N:ℝ)+1)/16 ≤ firstBlockJumpMass N := by
  classical
  let a := N+1
  have hgood := bad_squarefree_count_le a (by exact le_trans (by decide : 2≤256) hN)
  have hs := sqrt_two_mul_le_eighth a hN
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.Ico a (2*a-1)) (p := fun k => Squarefree (k+1))
  have hlen : ((Finset.Ico a (2*a-1)).card:ℝ)=(a:ℝ)-1 := by
    rw [Nat.card_Ico]
    have he : 2*a-1-a=a-1 := by omega
    rw [he,Nat.cast_sub (by omega : 1≤a)]
    norm_num
  have hpart' : (((Finset.Ico a (2*a-1)).filter (fun k => Squarefree (k+1))).card:ℝ)+
    (((Finset.Ico a (2*a-1)).filter (fun k => ¬Squarefree (k+1))).card:ℝ)=
      (a:ℝ)-1 := by
    rw [← Nat.cast_add,hpart,hlen]
  have ha' : (256:ℝ)≤a := by exact_mod_cast hN
  rw [firstBlockJumpMass_count]
  have ha_cast : (a:ℝ)=(N:ℝ)+1 := by dsimp [a]; push_cast; ring
  rw [← ha_cast]
  change (a:ℝ)/16≤ _
  linarith

/-- A coefficient-uniform inverse-linear obstruction, valid for every
real v,w and every N+1≥256. It distinguishes this family from the
unrestricted Báez–Duarte infimum. -/
theorem native_squarefree_density_floor (N : ℕ) (hN : 256≤N+1) (v w : ℝ) :
    1/(256*((N:ℝ)+1)) ≤
      ATK.Conditional.Riemann.residualSq (4*(N+1)) (threeCoeff N v w) := by
  have h := (div_le_div_of_nonneg_right (firstBlockJumpMass_density N hN)
    (show 0≤16*((N:ℝ)+1)^2 by positivity)).trans (native_jump_mass_floor N v w)
  convert h using 1
  have hz : (N:ℝ)+1≠0 := by positivity
  field_simp
  ring

open Filter Topology in
/-- The entire two-scale family is refuted as a route to o(1/N)
squared residual, regardless of how its coefficients are selected.
This does not refute residual convergence to zero itself. -/
theorem native_two_scale_not_o_inverse (v w : ℕ → ℝ) :
    ¬ Tendsto (fun N : ℕ => ((N:ℝ)+1) *
      ATK.Conditional.Riemann.residualSq (4*(N+1)) (threeCoeff N (v N) (w N)))
      atTop (𝓝 0) := by
  intro h
  have he : ∀ᶠ N : ℕ in atTop, (1/256:ℝ)≤((N:ℝ)+1) *
      ATK.Conditional.Riemann.residualSq (4*(N+1)) (threeCoeff N (v N) (w N)) := by
    filter_upwards [eventually_ge_atTop (255:ℕ)] with N hN
    have hf := native_squarefree_density_floor N (by omega) (v N) (w N)
    have hp : (0:ℝ)<(N:ℝ)+1 := by positivity
    have hm := mul_le_mul_of_nonneg_left hf hp.le
    have he' : ((N:ℝ)+1)*(1/(256*((N:ℝ)+1)))=1/256 := by field_simp
    rwa [he'] at hm
  have hh := ge_of_tendsto h he
  norm_num at hh

#print axioms interval_shifted_multiples
#print axioms interval_shifted_multiples_le
#print axioms inverse_square_interval_tail
#print axioms inverse_square_interval_le
#print axioms bad_squarefree_subset
#print axioms bad_squarefree_count_le
#print axioms sqrt_two_mul_le_eighth
#print axioms firstBlockJumpMass_density_exact_bound
#print axioms native_squarefree_explicit_floor
#print axioms firstBlockJumpMass_density
#print axioms native_squarefree_density_floor
#print axioms native_two_scale_not_o_inverse
end ATK.BDMobiusArithmetic
