import ATK.RHZetaResto20270102
import ATK.RHPolo20270102
import Mathlib.Analysis.Complex.RemovableSingularity

-- Serve a: rh (cota de Gabcke, tijolo 4b-iii). e^{−Nz}/(eᶻ−1) sem os polos ±2πik, |k| ≤ M.

/-! # Tirar os polos `±2πik` (`1 ≤ k ≤ M`) de `F_N(z) = e^{−Nz}/(eᶻ−1)`

`G(z) = F_N(z) − Σ_{b ∈ Pol M} 1/(z − b)` fora dos polos, completada nos polos pela forma local
`e^{−Nz}φ(z−a) + ψ(z−a) − Σ_{b ≠ a} 1/(z−b)`, com `φ(w) = 1/(eʷ−1) − 1/w` e `ψ(w) = (e^{−Nw}−1)/w`
(ambas dadas por `dslope`, logo holomorfas). Usa `f(z − 2πik) = f(z)`.
`G` é holomorfa em `{0 < |z| < 2π(M+1)}`.
-/

namespace ATK.RHRemovivel
open Complex Set Filter Topology Metric
open ATK.RHHankelGeral (Dom isOpen_Dom)
open ATK.RHZetaResto (FN)
open ATK.RHPolo (P)
open ATK.RHHankel (pt)

/-- `E(w) = (eʷ − 1)/w`, com `E(0) = 1`. -/
noncomputable def E : ℂ → ℂ := dslope cexp 0

/-- `φ(w) = 1/(eʷ − 1) − 1/w`, holomorfa em `|w| < 2π`. -/
noncomputable def φ : ℂ → ℂ := dslope (fun w => (E w)⁻¹) 0

/-- `ψ(w) = (e^{−Nw} − 1)/w`, inteira. -/
noncomputable def ψ (N : ℕ) : ℂ → ℂ := dslope (fun w => cexp (-(N : ℂ) * w)) 0

theorem E_zero : E 0 = 1 := by
  rw [E, dslope_same, Complex.deriv_exp, Complex.exp_zero]

theorem E_of_ne {w : ℂ} (hw : w ≠ 0) : E w = (cexp w - 1) / w := by
  rw [E, dslope_of_ne _ hw, slope_def_field, Complex.exp_zero, sub_zero]

theorem differentiable_E : Differentiable ℂ E := by
  have := (differentiableOn_dslope (f := cexp) (c := 0) (s := univ) univ_mem).mpr
    Complex.differentiable_exp.differentiableOn
  exact fun w => (this w trivial).differentiableAt univ_mem

theorem E_ne_zero {w : ℂ} (hw : ‖w‖ < 2 * Real.pi) : E w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | h0
  · rw [E_zero]; exact one_ne_zero
  · rw [E_of_ne h0]
    exact div_ne_zero (ATK.RHZetaResto.exp_ne_one_Dom ⟨norm_pos_iff.mpr h0, hw⟩) h0

theorem differentiableOn_φ : DifferentiableOn ℂ φ (ball 0 (2 * Real.pi)) := by
  have hinv : DifferentiableOn ℂ (fun w => (E w)⁻¹) (ball 0 (2 * Real.pi)) := fun w hw =>
    ((differentiable_E w).inv (E_ne_zero (by simpa using hw))).differentiableWithinAt
  exact (differentiableOn_dslope (ball_mem_nhds 0 (by positivity))).mpr hinv

theorem φ_of_ne {w : ℂ} (hw : w ≠ 0) (hw2 : ‖w‖ < 2 * Real.pi) : φ w = ATK.RHHankel.f w - w⁻¹ := by
  rw [φ, dslope_of_ne _ hw, slope_def_field, E_zero, inv_one, E_of_ne hw, sub_zero, ATK.RHHankel.f]
  have hne : cexp w - 1 ≠ 0 := ATK.RHZetaResto.exp_ne_one_Dom ⟨norm_pos_iff.mpr hw, hw2⟩
  field_simp

theorem differentiable_ψ (N : ℕ) : Differentiable ℂ (ψ N) := by
  have := (differentiableOn_dslope (f := fun w => cexp (-(N : ℂ) * w)) (c := 0) (s := univ) univ_mem).mpr
    (by fun_prop)
  exact fun w => (this w trivial).differentiableAt univ_mem

theorem ψ_of_ne (N : ℕ) {w : ℂ} (hw : w ≠ 0) : ψ N w = (cexp (-(N : ℂ) * w) - 1) / w := by
  rw [ψ, dslope_of_ne _ hw, slope_def_field, mul_zero, Complex.exp_zero, sub_zero]

/-! ## Os polos -/

/-- `β_j = 2π(j+1)`. -/
noncomputable def β (j : ℕ) : ℝ := 2 * Real.pi * (j + 1)

theorem β_pos (j : ℕ) : 0 < β j := by unfold β; positivity

noncomputable def PolS (M : ℕ) : Finset ℂ := (Finset.range M).image (fun j => (β j : ℂ) * I)
noncomputable def PolI (M : ℕ) : Finset ℂ := (Finset.range M).image (fun j => ((-β j : ℝ) : ℂ) * I)
noncomputable def Pol (M : ℕ) : Finset ℂ := PolS M ∪ PolI M

theorem exp_pol {M : ℕ} {b : ℂ} (hb : b ∈ Pol M) : cexp b = 1 := by
  rcases Finset.mem_union.mp hb with h | h <;> obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
  · rw [β, show ((2 * Real.pi * (j + 1) : ℝ) : ℂ) * I = ((j + 1 : ℕ) : ℤ) * (2 * Real.pi * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  · have := Complex.exp_int_mul_two_pi_mul_I (-((j + 1 : ℕ) : ℤ))
    rw [β]; push_cast at this ⊢
    rw [show (-(2 * (Real.pi : ℂ) * ((j : ℂ) + 1))) * I = -((j : ℂ) + 1) * (2 * Real.pi * I) by ring]
    exact this

theorem norm_pol {M : ℕ} {b : ℂ} (hb : b ∈ Pol M) : 2 * Real.pi ≤ ‖b‖ ∧ ‖b‖ ≤ 2 * Real.pi * M := by
  rcases Finset.mem_union.mp hb with h | h <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h <;>
    have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.mp hj
  · have hn : ‖((j : ℂ) + 1)‖ = j + 1 := by
      rw [show ((j : ℂ) + 1) = ((j + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp [β, abs_of_pos Real.pi_pos, hn]; constructor <;> nlinarith [Real.pi_pos, (j.cast_nonneg : (0:ℝ) ≤ j)]
  · have hn : ‖((j : ℂ) + 1)‖ = j + 1 := by
      rw [show ((j : ℂ) + 1) = ((j + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp [β, abs_of_pos Real.pi_pos, hn]; constructor <;> nlinarith [Real.pi_pos, (j.cast_nonneg : (0:ℝ) ≤ j)]

theorem re_pol {M : ℕ} {b : ℂ} (hb : b ∈ Pol M) : b.re = 0 := by
  rcases Finset.mem_union.mp hb with h | h <;> obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h <;> simp

theorem pol_ne_zero {M : ℕ} {b : ℂ} (hb : b ∈ Pol M) : b ≠ 0 := by
  intro h; have := (norm_pol hb).1; rw [h, norm_zero] at this; linarith [Real.pi_pos]

/-- Um `z` do domínio com `eᶻ = 1` é um polo. -/
theorem mem_pol {M : ℕ} {z : ℂ} (hz : z ∈ Dom (2 * Real.pi * (M + 1))) (he : cexp z = 1) : z ∈ Pol M := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have hnorm : ‖z‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [hn]; simp [abs_of_pos Real.pi_pos]
  have h0 := hz.1; have h2 := hz.2
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; simp [hn] at h0
  have hlt : |(n : ℝ)| < M + 1 := by
    rw [hnorm] at h2; nlinarith [Real.pi_pos]
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have hk : ∃ j : ℕ, n = -((j : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    obtain ⟨j, rfl⟩ := hk
    have : (j : ℝ) + 1 < M + 1 := by
      have : |((-((j : ℤ) + 1) : ℤ) : ℝ)| = j + 1 := by push_cast; rw [abs_neg]; exact abs_of_pos (by positivity)
      linarith
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by exact_mod_cast (by linarith : (j:ℝ) < M)), ?_⟩)
    rw [hn, β]; push_cast; ring
  · have hk : ∃ j : ℕ, n = (j : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    obtain ⟨j, rfl⟩ := hk
    have : (j : ℝ) + 1 < M + 1 := by
      have : |(((j : ℤ) + 1 : ℤ) : ℝ)| = j + 1 := by push_cast; exact abs_of_pos (by positivity)
      linarith
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by exact_mod_cast (by linarith : (j:ℝ) < M)), ?_⟩)
    rw [hn, β]; push_cast; ring

noncomputable def PM (M : ℕ) (z : ℂ) : ℂ := ∑ b ∈ Pol M, P b z

/-- A função sem polos. -/
noncomputable def G (N M : ℕ) (z : ℂ) : ℂ :=
  if cexp z = 1 then cexp (-(N : ℂ) * z) * φ 0 + ψ N 0 - PM M z else FN N z - PM M z

theorem exp_neg_nat_mul_of_exp_eq_one {a : ℂ} (ha : cexp a = 1) (N : ℕ) : cexp (-(N : ℂ) * a) = 1 := by
  rw [show -(N : ℂ) * a = -((N : ℂ) * a) by ring, Complex.exp_neg, Complex.exp_nat_mul, ha, one_pow, inv_one]

theorem f_periodica {z a : ℂ} (ha : cexp a = 1) : ATK.RHHankel.f (z - a) = ATK.RHHankel.f z := by
  rw [ATK.RHHankel.f, ATK.RHHankel.f, Complex.exp_sub, ha, div_one]

theorem differentiableAt_PM_erase (M : ℕ) {a : ℂ} (ha : a ∈ Pol M) :
    DifferentiableAt ℂ (fun z => PM M z - P a z) a := by
  have h : (fun z => PM M z - P a z) = fun z => ∑ b ∈ (Pol M).erase a, P b z := by
    funext z; rw [PM, ← Finset.add_sum_erase _ _ ha]; ring
  rw [h]
  refine DifferentiableAt.fun_sum fun b hb => ?_
  have hne : a - b ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
  exact (differentiableAt_id.sub_const b).inv hne

theorem differentiableAt_PM_of_not {M : ℕ} {z : ℂ} (hz : cexp z ≠ 1) : DifferentiableAt ℂ (PM M) z := by
  unfold PM
  refine DifferentiableAt.fun_sum fun b hb => ?_
  have hne : z - b ≠ 0 := by
    intro h; rw [sub_eq_zero.mp h] at hz; exact hz (exp_pol hb)
  exact (differentiableAt_id.sub_const b).inv hne

theorem norm_sub_pol {M : ℕ} {a b : ℂ} (ha : a ∈ Pol M) (hb : b ∈ Pol M) (hab : a ≠ b) : 2 * Real.pi ≤ ‖a - b‖ := by
  have hea : cexp (a - b) = 1 := by rw [Complex.exp_sub, exp_pol ha, exp_pol hb, div_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hea
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact hab (sub_eq_zero.mp hn)
  rw [hn]; simp [abs_of_pos Real.pi_pos]
  have : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  nlinarith [Real.pi_pos]

theorem differentiableOn_G (N M : ℕ) : DifferentiableOn ℂ (G N M) (Dom (2 * Real.pi * (M + 1))) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases he : cexp z = 1
  · -- polo `a = z`
    have ha : z ∈ Pol M := mem_pol hz he
    obtain ⟨a, rfl⟩ : ∃ a, a = z := ⟨z, rfl⟩
    have hL : DifferentiableAt ℂ (fun w => cexp (-(N : ℂ) * w) * φ (w - a) + ψ N (w - a) - (PM M w - P a w)) a := by
      have h1 : DifferentiableAt ℂ (fun w => φ (w - a)) a := by
        have hb : ball (0:ℂ) (2 * Real.pi) ∈ 𝓝 (a - a) := by rw [sub_self]; exact ball_mem_nhds 0 Real.two_pi_pos
        have := differentiableOn_φ.differentiableAt hb
        exact DifferentiableAt.comp (g := φ) (f := fun w : ℂ => w - a) a this (by fun_prop)
      have h2 : DifferentiableAt ℂ (fun w => ψ N (w - a)) a :=
        DifferentiableAt.comp (g := ψ N) (f := fun w : ℂ => w - a) a (differentiable_ψ N _) (by fun_prop)
      exact (((by fun_prop : DifferentiableAt ℂ (fun w => cexp (-(N : ℂ) * w)) a).mul h1).add h2).sub
        (differentiableAt_PM_erase M ha)
    refine hL.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds a (show (0 : ℝ) < Real.pi by positivity)] with w hw
    have hwa : ‖w - a‖ < Real.pi := by simpa [dist_eq_norm] using hw
    rcases eq_or_ne w a with rfl | hne
    · simp [G, he, P, sub_self]
    · have hw1 : cexp w ≠ 1 := by
        intro h1
        have hea : cexp (w - a) = 1 := by rw [Complex.exp_sub, h1, he, div_one]
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hea
        have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact hne (sub_eq_zero.mp hn)
        have : ‖w - a‖ = |(n : ℝ)| * (2 * Real.pi) := by rw [hn]; simp [abs_of_pos Real.pi_pos]
        have h1' : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
        nlinarith [Real.pi_pos]
      have hwa0 : w - a ≠ 0 := sub_ne_zero.mpr hne
      have hwa2 : ‖w - a‖ < 2 * Real.pi := by linarith [Real.pi_pos]
      simp only [G, hw1, ite_false]
      rw [φ_of_ne hwa0 hwa2, ψ_of_ne N hwa0, f_periodica he, FN, P]
      have hNa := exp_neg_nat_mul_of_exp_eq_one he N
      have hexp : cexp (-(N : ℂ) * (w - a)) = cexp (-(N : ℂ) * w) := by
        rw [show -(N : ℂ) * (w - a) = -(N : ℂ) * w - (-(N : ℂ) * a) by ring, Complex.exp_sub, hNa, div_one]
      rw [hexp]
      field_simp
      ring
  · have hnb : ∀ᶠ w in 𝓝 z, cexp w ≠ 1 :=
      (Complex.continuous_exp.continuousAt.eventually_ne he)
    have hd : DifferentiableAt ℂ (fun w => FN N w - PM M w) z := by
      have hf := (ATK.RHHankel.hasDerivAt_f (sub_ne_zero.mpr he)).differentiableAt
      exact (((by fun_prop : DifferentiableAt ℂ (fun w => cexp (-(N : ℂ) * w)) z).mul hf)).sub
        (differentiableAt_PM_of_not he)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hnb] with w hw
    simp [G, hw]


/-! ## Cotas de `G` e decomposição -/

noncomputable def ρM (M : ℕ) : ℝ := 2 * Real.pi * (M + 1)

noncomputable def CG (N M : ℕ) : ℝ := ATK.RHZetaResto.CN N + M + 1 + 2 * M * ρM M

theorem G_eq {N M : ℕ} {z : ℂ} (hz : cexp z ≠ 1) : G N M z = FN N z - PM M z := by simp [G, hz]

theorem exp_real_ne_one {x : ℝ} (hx : 0 < x) : cexp (x : ℂ) ≠ 1 := by
  rw [← Complex.ofReal_exp]; exact_mod_cast (by linarith [Real.add_one_lt_exp hx.ne'] : (1:ℝ) < Real.exp x).ne'

theorem card_pol (M : ℕ) : ((Pol M).card : ℝ) ≤ 2 * M := by
  have h := Finset.card_union_le (PolS M) (PolI M)
  have h1 : (PolS M).card ≤ M := (Finset.card_image_le).trans (Finset.card_range M).le
  have h2 : (PolI M).card ≤ M := (Finset.card_image_le).trans (Finset.card_range M).le
  have : (Pol M).card ≤ 2 * M := by unfold Pol; omega
  exact_mod_cast this

theorem norm_PM_le {M : ℕ} {z : ℂ} (hb : ∀ b ∈ Pol M, ‖P b z‖ ≤ 1) : ‖PM M z‖ ≤ 2 * M := by
  calc ‖PM M z‖ ≤ ∑ b ∈ Pol M, ‖P b z‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ Pol M, (1 : ℝ) := Finset.sum_le_sum hb
    _ = (Pol M).card := by simp
    _ ≤ 2 * M := card_pol M

theorem norm_P_real_le_one {M : ℕ} (x : ℝ) : ∀ b ∈ Pol M, ‖P b x‖ ≤ 1 := by
  intro b hb
  refine (ATK.RHPolo.norm_P_le_a (pol_ne_zero hb) (re_pol hb) x).trans ?_
  have := (norm_pol hb).1
  rw [inv_le_one₀ (by linarith [Real.pi_pos])]; linarith [Real.two_le_pi]

theorem norm_P_small_le_one {M : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ∀ b ∈ Pol M, ‖P b z‖ ≤ 1 := by
  intro b hb
  have h1 := (norm_pol hb).1
  have h2 : ‖b‖ - ‖z‖ ≤ ‖z - b‖ := by have := norm_sub_norm_le b z; rw [norm_sub_rev] at this; linarith
  rw [P, norm_inv, inv_le_one₀ (by linarith [Real.two_le_pi])]
  linarith [Real.two_le_pi]

theorem hreal_G (N M : ℕ) : ∀ x : ℝ, 0 < x → x < ρM M → ‖G N M x‖ ≤ CG N M / x := by
  intro x hx hxρ
  rw [G_eq (exp_real_ne_one hx)]
  have h1 := ATK.RHZetaResto.norm_FN_real N hx
  have h2 := norm_PM_le (norm_P_real_le_one (M := M) x)
  have hCN := ATK.RHZetaResto.one_le_CN N
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  rw [le_div_iff₀ hx]
  calc ‖FN N x - PM M x‖ * x ≤ (x⁻¹ + 2 * M) * x := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = 1 + 2 * M * x := by field_simp
    _ ≤ CG N M := by
        unfold CG
        have : 2 * M * x ≤ 2 * M * ρM M := by gcongr
        nlinarith

theorem hsmall_G (N M : ℕ) : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 1 / 2 → ‖G N M z‖ ≤ CG N M / ‖z‖ := by
  intro z hz hz2
  have hne : cexp z ≠ 1 := fun h => by
    have := ATK.RHZetaResto.exp_ne_one_Dom (z := z) ⟨hz, by linarith [Real.two_le_pi]⟩
    exact this (sub_eq_zero.mpr h)
  rw [G_eq hne]
  have h1 := ATK.RHZetaResto.hsmall_FN N z hz hz2
  have h2 := norm_PM_le (norm_P_small_le_one (M := M) hz2)
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  have hρ : 0 ≤ ρM M := by unfold ρM; positivity
  rw [le_div_iff₀ hz]
  calc ‖FN N z - PM M z‖ * ‖z‖ ≤ (ATK.RHZetaResto.CN N / ‖z‖ + 2 * M) * ‖z‖ := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = ATK.RHZetaResto.CN N + 2 * M * ‖z‖ := by field_simp
    _ ≤ CG N M := by
        unfold CG
        have : 2 * M * ‖z‖ ≤ M := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM) hρ]

/-- No círculo `|z| = δ` com `2πM < δ < 2π(M+1)` não há polos de `eᶻ`. -/
theorem exp_pt_ne_one {M : ℕ} {δ : ℝ} (h1 : 2 * Real.pi * M < δ) (h2 : δ < ρM M) (φ : ℝ) :
    cexp (pt δ φ) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) h1
  have hnorm := ATK.RHHankel.norm_pt δ φ hδ0.le
  rw [hn] at hnorm
  simp [abs_of_pos Real.pi_pos] at hnorm
  unfold ρM at h2
  have hA : (M : ℝ) < |(n : ℝ)| := by nlinarith [Real.pi_pos]
  have hB : |(n : ℝ)| < M + 1 := by nlinarith [Real.pi_pos]
  have hA' : (M : ℤ) < |n| := by rw [← Int.cast_abs] at hA; exact_mod_cast hA
  have hB' : |n| < (M : ℤ) + 1 := by rw [← Int.cast_abs] at hB; exact_mod_cast hB
  omega


theorem differentiableAt_FN {N : ℕ} {z : ℂ} (hz : cexp z ≠ 1) : DifferentiableAt ℂ (FN N) z :=
  (by fun_prop : DifferentiableAt ℂ (fun w => cexp (-(N : ℂ) * w)) z).mul
    (ATK.RHHankel.hasDerivAt_f (sub_ne_zero.mpr hz)).differentiableAt

theorem intInt_gFN (N : ℕ) {s : ℂ} (hs : 1 < s.re) {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (ATK.RHHankelGeral.g (FN N) s) MeasureTheory.volume 0 b := by
  refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) (r := s.re - 2) (by linarith)).mono_fun ?_ ?_
  · rw [uIoc_of_le hb.le]
    exact (ContinuousOn.aestronglyMeasurable (fun x hx => (ATK.RHHankelGeral.contAt_g_of s hx.1
      (ATK.RHZetaResto.contAt_FN_real N hx.1)).continuousWithinAt) measurableSet_Ioc)
  · rw [uIoc_of_le hb.le]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    show ‖ATK.RHHankelGeral.g (FN N) s x‖ ≤ ‖x ^ (s.re - 2)‖
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ATK.RHHankelGeral.g, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hx.1]
    have : x ^ (s.re - 2) = x ^ ((s - 1).re) * x⁻¹ := by
      rw [show s.re - 2 = (s - 1).re - 1 by simp; ring, Real.rpow_sub_one hx.1.ne', div_eq_mul_inv]
    rw [this]
    exact mul_le_mul_of_nonneg_left (ATK.RHZetaResto.norm_FN_real N hx.1) (Real.rpow_nonneg hx.1.le _)

/-- **Decomposição**: para `Re s > 1` e `2πM < δ < 2π(M+1)`,
`K(F_N) s δ − (e^{2πis}−1)∫₀^δ x^{s−1}F_N = Σ_{b ∈ Pol M} R b s δ`. -/
theorem decomp {N M : ℕ} {s : ℂ} (hs : 1 < s.re) {δ : ℝ} (h1 : 2 * Real.pi * M < δ) (h2 : δ < ρM M) :
    ATK.RHHankelGeral.K (FN N) s δ - ATK.RHPolo.c s * ATK.RHHankelGeral.J (FN N) s δ =
      ∑ b ∈ Pol M, ATK.RHPolo.R b s δ := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (by have : (0:ℝ) ≤ M := M.cast_nonneg; positivity) h1
  have hG : DifferentiableOn ℂ (G N M) (Dom (ρM M)) := differentiableOn_G N M
  have hcirc := ATK.RHHankelGeral.circulo_eq_salto hG (hreal_G N M) (r₀ := 1 / 2) (by norm_num)
    (hsmall_G N M) hs hδ0 h2
  have hpt := exp_pt_ne_one h1 h2
  have hcontFN : Continuous fun φ : ℝ => ATK.RHHankelGeral.u (FN N) s δ φ := by
    refine continuous_iff_continuousAt.mpr fun φ => ?_
    have hp : Continuous fun φ : ℝ => pt δ φ := by unfold pt; fun_prop
    have hl : Continuous fun φ : ℝ => ATK.RHHankel.lift s δ φ := by unfold ATK.RHHankel.lift; fun_prop
    exact hl.continuousAt.mul (ContinuousAt.comp (g := FN N) (f := fun φ => pt δ φ)
      (differentiableAt_FN (hpt φ)).continuousAt hp.continuousAt)
  have hcontP : ∀ b ∈ Pol M, Continuous fun φ : ℝ => ATK.RHHankelGeral.u (P b) s δ φ := by
    intro b hb
    refine continuous_iff_continuousAt.mpr fun φ => ?_
    have hp : Continuous fun φ : ℝ => pt δ φ := by unfold pt; fun_prop
    have hl : Continuous fun φ : ℝ => ATK.RHHankel.lift s δ φ := by unfold ATK.RHHankel.lift; fun_prop
    have hne : pt δ φ - b ≠ 0 := by
      intro h; have := hpt φ; rw [sub_eq_zero.mp h] at this; exact this (exp_pol hb)
    have hc : ContinuousAt (P b) (pt δ φ) := by
      unfold P; exact (continuousAt_id.sub continuousAt_const).inv₀ hne
    exact hl.continuousAt.mul (ContinuousAt.comp (g := P b) (f := fun φ => pt δ φ) hc hp.continuousAt)
  have hKG : ATK.RHHankelGeral.K (G N M) s δ =
      ATK.RHHankelGeral.K (FN N) s δ - ∑ b ∈ Pol M, ATK.RHHankelGeral.K (P b) s δ := by
    simp only [ATK.RHHankelGeral.K]
    have hu : ∀ φ : ℝ, ATK.RHHankelGeral.u (G N M) s δ φ =
        ATK.RHHankelGeral.u (FN N) s δ φ - ∑ b ∈ Pol M, ATK.RHHankelGeral.u (P b) s δ φ := by
      intro φ
      simp only [ATK.RHHankelGeral.u, G_eq (hpt φ), PM, mul_sub, Finset.mul_sum]
    simp_rw [hu]
    rw [intervalIntegral.integral_sub (hcontFN.intervalIntegrable _ _)
      (continuous_finsetSum _ hcontP |>.intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum (fun b hb => (hcontP b hb).intervalIntegrable _ _),
      mul_sub, Finset.mul_sum]
  have hJG : ATK.RHHankelGeral.J (G N M) s δ =
      ATK.RHHankelGeral.J (FN N) s δ - ∑ b ∈ Pol M, ATK.RHHankelGeral.J (P b) s δ := by
    simp only [ATK.RHHankelGeral.J]
    have hint : ∀ b ∈ Pol M, IntervalIntegrable (ATK.RHHankelGeral.g (P b) s) MeasureTheory.volume 0 δ :=
      fun b hb => ATK.RHPolo.intInt_gP (pol_ne_zero hb) (re_pol hb) (by linarith) δ hδ0
    rw [intervalIntegral.integral_congr_ae (g := fun x => ATK.RHHankelGeral.g (FN N) s x -
        ∑ b ∈ Pol M, ATK.RHHankelGeral.g (P b) s x) (Eventually.of_forall fun x hx => by
      rw [uIoc_of_le hδ0.le] at hx
      simp only [ATK.RHHankelGeral.g, G_eq (exp_real_ne_one hx.1), PM, mul_sub, Finset.mul_sum])]
    have hsum : IntervalIntegrable (fun x => ∑ b ∈ Pol M, ATK.RHHankelGeral.g (P b) s x) MeasureTheory.volume 0 δ := by
      have := IntervalIntegrable.sum (Pol M) hint
      convert this using 1; funext x; simp [Finset.sum_apply]
    rw [intervalIntegral.integral_sub (intInt_gFN N hs hδ0) hsum, intervalIntegral.integral_finsetSum hint]
  have hc : ATK.RHPolo.c s = cexp (2 * Real.pi * I * s) - 1 := rfl
  rw [hKG, hJG] at hcirc
  simp only [ATK.RHPolo.R]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
  linear_combination hcirc

end ATK.RHRemovivel
