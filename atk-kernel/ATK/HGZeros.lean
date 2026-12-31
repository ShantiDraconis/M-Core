import ATK.ZeroClasses.JensenLocal
import ATK.ZeroClasses.CanonicoInteira

/-!
# Hadamard geral (ordem ≤ 3/2), parte 1: os zeros e `Σ 1/|ρ|^p < ∞` para `p > 3/2`

Para `f` inteira com `f(0) ≠ 0` e `‖f(z)‖ ≤ A·e^{B(1+‖z‖)^{3/2}}`:
* as ordens são finitas (`ordem_ne_top`) e os zeros ficam longe de `0` (`longe_zero`);
* **Jensen** (`jensen_bola`): os zeros em `‖z‖ ≤ R`, com multiplicidade, somam `≤ L f R`;
* **`Σ_{(ρ,j)} 1/|ρ|^p < ∞`** para `p > 3/2` (`summable_pot`), por blocos diádicos.

Base da fatoração de Hadamard de `H_t` (N5/N7 de de Bruijn–Newman).
-/

open Complex Set Filter Topology Metric
open scoped Real

namespace ATK.HG

/-- As hipóteses: inteira, `f(0) ≠ 0`, crescimento de ordem `≤ 3/2`. -/
structure Ordem32 (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  zero : f 0 ≠ 0
  cresc : ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ z, ‖f z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ (3 / 2 : ℝ))

variable {f : ℂ → ℂ}

/-- Os zeros. -/
def Zf (f : ℂ → ℂ) : Set ℂ := {z | f z = 0}

/-- Os zeros com multiplicidade. -/
abbrev ZMf (f : ℂ → ℂ) := Σ ρ : Zf f, Fin (analyticOrderNatAt f (ρ : ℂ))

abbrev rf (q : ZMf f) : ℂ := ((q.1 : Zf f) : ℂ)

theorem ordem_ne_top (h : Ordem32 f) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ f univ := fun z _ => h.diff.analyticAt z
  refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ z) ?_
  rw [analyticOrderAt_eq_zero.mpr (Or.inr h.zero)]
  exact ENat.zero_ne_top

theorem longe_zero (h : Ordem32 f) : ∃ δ > 0, ∀ ρ ∈ Zf f, δ ≤ ‖ρ‖ := by
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), f z ≠ 0 := h.diff.continuous.continuousAt.eventually_ne h.zero
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun ρ hρ => ?_⟩
  by_contra hc
  rw [not_le] at hc
  exact hball (by rwa [dist_zero_right]) hρ

theorem rf_ne_zero (h : Ordem32 f) (q : ZMf f) : rf q ≠ 0 := by
  intro h0
  have h1 : f (rf q) = 0 := q.1.2
  rw [h0] at h1
  exact h.zero h1

/-! ## Jensen -/

/-- A cota de Jensen: `L f A B R = log(max 1 (A e^{B(1+2R)^{3/2}}) / ‖f 0‖) / log 2`. -/
noncomputable def L (f : ℂ → ℂ) (A B R : ℝ) : ℝ :=
  Real.log (max 1 (A * Real.exp (B * (1 + 2 * R) ^ (3 / 2 : ℝ))) / ‖f 0‖) / Real.log 2

theorem jensen_bola (h : Ordem32 f) {A B : ℝ}
    (hc : ∀ z, ‖f z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ (3 / 2 : ℝ))) {R : ℝ} (hR : 0 < R)
    (S : Finset ℂ) (hS : ∀ w ∈ S, w ∈ closedBall (0 : ℂ) R) :
    ∑ w ∈ S, (analyticOrderNatAt f w : ℝ) ≤ L f A B R := by
  have hr : 0 < |R| := by rw [abs_of_pos hR]; exact hR
  have hrR : |R| < |2 * R| := by rw [abs_of_pos hR, abs_of_pos (by linarith)]; linarith
  have hM : 1 ≤ max 1 (A * Real.exp (B * (1 + 2 * R) ^ (3 / 2 : ℝ))) := le_max_left _ _
  have han : AnalyticOnNhd ℂ f (closedBall 0 |2 * R|) := fun z _ => h.diff.analyticAt z
  have hb : ∀ z ∈ sphere (0 : ℂ) |2 * R|,
      ‖f z‖ ≤ max 1 (A * Real.exp (B * (1 + 2 * R) ^ (3 / 2 : ℝ))) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, abs_of_pos (by linarith)] at hz
    refine (hc z).trans (le_trans ?_ (le_max_right _ _))
    rw [hz]
  have J := AnalyticOnNhd.sum_divisor_le hr hrR hM han h.zero hb
  rw [abs_of_pos hR] at J
  have e : 2 * R / R = 2 := by field_simp
  rw [e] at J
  have hU : IsCompact (closedBall (0 : ℂ) |R|) := isCompact_closedBall _ _
  have han' : AnalyticOnNhd ℂ f (closedBall 0 |R|) := fun z _ => h.diff.analyticAt z
  have hS' : ∀ w ∈ S, w ∈ closedBall (0 : ℂ) |R| := by rw [abs_of_pos hR]; exact hS
  have hsum := ATK.ZeroClasses.JensenLocal.soma_ordem_le hU han' S hS' (fun w _ => ordem_ne_top h w)
  have hsumR : ((∑ w ∈ S, (analyticOrderNatAt f w : ℤ) : ℤ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 |R|) u : ℤ) : ℝ) := by exact_mod_cast hsum
  push_cast at hsumR
  unfold L
  rw [abs_of_pos hR] at hsumR
  linarith

/-! ## `Σ m_ρ/|ρ|^p < ∞` para `p > 3/2`, por blocos diádicos -/

theorem pow_rpow_comm {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (p : ℝ) : (a ^ k) ^ p = (a ^ p) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

/-- O bloco diádico de `ρ`: `2^κ ≤ 1 + ‖ρ‖ < 2^{κ+1}`. -/
noncomputable def kap (ρ : ℂ) : ℕ := Nat.log 2 ⌊1 + ‖ρ‖⌋₊

theorem kap_spec (ρ : ℂ) : (2 : ℝ) ^ kap ρ ≤ 1 + ‖ρ‖ ∧ 1 + ‖ρ‖ < (2 : ℝ) ^ (kap ρ + 1) := by
  have h1 : 1 ≤ 1 + ‖ρ‖ := by linarith [norm_nonneg ρ]
  have hfl : 1 ≤ ⌊1 + ‖ρ‖⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have hne : ⌊1 + ‖ρ‖⌋₊ ≠ 0 := by omega
  have ha := Nat.pow_log_le_self 2 hne
  have hb := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊1 + ‖ρ‖⌋₊
  constructor
  · calc (2 : ℝ) ^ kap ρ = ((2 ^ kap ρ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊1 + ‖ρ‖⌋₊ : ℝ) := by exact_mod_cast ha
      _ ≤ 1 + ‖ρ‖ := Nat.floor_le (by linarith)
  · have hb' : ⌊1 + ‖ρ‖⌋₊ + 1 ≤ 2 ^ (kap ρ + 1) := hb
    calc 1 + ‖ρ‖ < (⌊1 + ‖ρ‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ (2 : ℝ) ^ (kap ρ + 1) := by exact_mod_cast hb'

/-- O termo de comparação do bloco `k`. -/
noncomputable def gk (f : ℂ → ℂ) (A B c p : ℝ) (k : ℕ) : ℝ :=
  c * L f A B ((2 : ℝ) ^ (k + 1)) * (((2 : ℝ) ^ p)⁻¹) ^ k

theorem L_le (A B R : ℝ) (_hA : 0 < A) (hB : 0 ≤ B) (hR : 0 ≤ R) (h0 : f 0 ≠ 0) :
    L f A B R ≤ (|Real.log A| + |Real.log ‖f 0‖| + B * (1 + 2 * R) ^ (3 / 2 : ℝ)) / Real.log 2 := by
  unfold L
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hl2.le
  have hf0 : 0 < ‖f 0‖ := norm_pos_iff.mpr h0
  have hX : 0 ≤ B * (1 + 2 * R) ^ (3 / 2 : ℝ) :=
    mul_nonneg hB (Real.rpow_nonneg (by linarith) _)
  have hmax : max 1 (A * Real.exp (B * (1 + 2 * R) ^ (3 / 2 : ℝ))) ≤
      max 1 A * Real.exp (B * (1 + 2 * R) ^ (3 / 2 : ℝ)) := by
    have he : 1 ≤ Real.exp (B * (1 + 2 * R) ^ (3 / 2 : ℝ)) := Real.one_le_exp hX
    refine max_le ?_ ?_
    · nlinarith [le_max_left 1 A]
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hpos : 0 < max 1 (A * Real.exp (B * (1 + 2 * R) ^ (3 / 2 : ℝ))) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [Real.log_div hpos.ne' hf0.ne']
  have h1 := Real.log_le_log hpos hmax
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
  have h2 : Real.log (max 1 A) ≤ |Real.log A| := by
    rcases le_total A 1 with h | h
    · rw [max_eq_left h, Real.log_one]; exact abs_nonneg _
    · rw [max_eq_right h]; exact le_abs_self _
  have h3 : -Real.log ‖f 0‖ ≤ |Real.log ‖f 0‖| := neg_le_abs _
  linarith

theorem L_nonneg {A B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (h0 : f 0 ≠ 0)
    (hcr : ∀ z, ‖f z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ (3 / 2 : ℝ))) : 0 ≤ L f A B R := by
  unfold L
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine div_nonneg (Real.log_nonneg ?_) hl2.le
  rw [le_div_iff₀ (norm_pos_iff.mpr h0), one_mul]
  have h1 := hcr 0
  rw [norm_zero, add_zero, Real.one_rpow, mul_one] at h1
  have hA : 0 ≤ A := by
    by_contra hneg
    rw [not_le] at hneg
    have : A * Real.exp B < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
    linarith [norm_nonneg (f 0)]
  refine h1.trans (le_trans ?_ (le_max_right _ _))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  have : (1 : ℝ) ≤ (1 + 2 * R) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  nlinarith

theorem summable_gk (A B c p : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 ≤ c) (hp : 3 / 2 < p)
    (h0 : f 0 ≠ 0) (hcr : ∀ z, ‖f z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ (3 / 2 : ℝ))) :
    Summable (gk f A B c p) := by
  set r : ℝ := ((2 : ℝ) ^ p)⁻¹ with hr
  set s : ℝ := (2 : ℝ) ^ (3 / 2 : ℝ) with hs
  have h2p : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr]; exact inv_lt_one_of_one_lt₀ h2p
  have hsr : s * r < 1 := by
    rw [hr, hs, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := c * (|Real.log A| + |Real.log ‖f 0‖|) / Real.log 2 with hK
  set K' := c * B * s ^ 3 / Real.log 2 with hK'
  have hgeo1 : Summable (fun k : ℕ => K * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left K
  have hgeo2 : Summable (fun k : ℕ => K' * (s * r) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hsr).mul_left K'
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hgeo1.add hgeo2)
  · unfold gk
    have : 0 ≤ L f A B ((2 : ℝ) ^ (k + 1)) := L_nonneg hB (by positivity) h0 hcr
    positivity
  · unfold gk
    have hLk := L_le A B ((2 : ℝ) ^ (k + 1)) hA hB (by positivity) h0
    have hpow : (1 + 2 * (2 : ℝ) ^ (k + 1)) ^ (3 / 2 : ℝ) ≤ s ^ 3 * s ^ k := by
      have h1 : 1 + 2 * (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 3) := by
        have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
        rw [show (2 : ℝ) ^ (k + 3) = 4 * 2 ^ (k + 1) by ring]
        linarith
      calc (1 + 2 * (2 : ℝ) ^ (k + 1)) ^ (3 / 2 : ℝ) ≤ ((2 : ℝ) ^ (k + 3)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = s ^ (k + 3) := by rw [hs]; exact pow_rpow_comm (by norm_num) _ _
        _ = s ^ 3 * s ^ k := by ring
    have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
    calc c * L f A B ((2 : ℝ) ^ (k + 1)) * r ^ k
        ≤ c * ((|Real.log A| + |Real.log ‖f 0‖| + B * (s ^ 3 * s ^ k)) / Real.log 2) * r ^ k := by
          gcongr
          exact hLk.trans (div_le_div_of_nonneg_right (by gcongr) hl2.le)
      _ = K * r ^ k + K' * (s * r) ^ k := by
          rw [hK, hK', mul_pow]
          field_simp

theorem inv_pow_le {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) {ρ : ℂ} (hρ : δ ≤ ‖ρ‖) (k : ℕ)
    (hk : (2 : ℝ) ^ k ≤ 1 + ‖ρ‖) :
    1 / ‖ρ‖ ^ p ≤ ((1 + δ) / δ) ^ p * (((2 : ℝ) ^ p)⁻¹) ^ k := by
  have hρ0 : 0 < ‖ρ‖ := lt_of_lt_of_le hδ hρ
  have h1 : 1 + ‖ρ‖ ≤ (1 + δ) / δ * ‖ρ‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith
  have h2 : (1 + ‖ρ‖) ^ p ≤ ((1 + δ) / δ) ^ p * ‖ρ‖ ^ p := by
    rw [← Real.mul_rpow (by positivity) hρ0.le]
    exact Real.rpow_le_rpow (by positivity) h1 hp
  have h3 : ((2 : ℝ) ^ p) ^ k ≤ (1 + ‖ρ‖) ^ p := by
    rw [← pow_rpow_comm (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hk hp
  have hpos : 0 < ‖ρ‖ ^ p := Real.rpow_pos_of_pos hρ0 p
  have h2p : 0 < ((2 : ℝ) ^ p) ^ k := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hpos h2p, one_mul]
  linarith

/-- **`Σ_ρ m_ρ/|ρ|^p < ∞`** para `p > 3/2`. -/
theorem soma_ordem_inv_pot (h : Ordem32 f) {p : ℝ} (hp : 3 / 2 < p) :
    Summable (fun ρ : Zf f => (analyticOrderNatAt f (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ p) := by
  classical
  obtain ⟨A, B, hA, hB, hcr⟩ := h.cresc
  obtain ⟨δ, hδ, hδZ⟩ := longe_zero h
  have hp0 : (0 : ℝ) ≤ p := by linarith
  set c : ℝ := ((1 + δ) / δ) ^ p with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hgk0 : ∀ k, 0 ≤ gk f A B c p k := fun k => by
    unfold gk
    have : 0 ≤ L f A B ((2 : ℝ) ^ (k + 1)) := L_nonneg hB (by positivity) h.zero hcr
    positivity
  refine summable_of_sum_le (c := ∑' k, gk f A B c p k) (fun ρ => by
      have := Real.rpow_nonneg (norm_nonneg ((ρ : ℂ))) p
      positivity) (fun u => ?_)
  set F : ℂ → ℝ := fun ρ => (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ p with hF
  set v := u.map (Function.Embedding.subtype (· ∈ Zf f)) with hv
  have hsum : ∑ x ∈ u, (analyticOrderNatAt f (x : ℂ) : ℝ) / ‖(x : ℂ)‖ ^ p = ∑ ρ ∈ v, F ρ := by
    rw [hv, Finset.sum_map]
    rfl
  have hvZ : ∀ ρ ∈ v, ρ ∈ Zf f := by
    intro ρ hρ
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hρ
    exact a.2
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (fun ρ hρ => Finset.mem_image_of_mem kap hρ)]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_)
    ((summable_gk A B c p hA hB hc0 hp h.zero hcr).sum_le_tsum _ (fun i _ => hgk0 i))
  set W := v.filter (fun ρ => kap ρ = k) with hW
  have hWv : ∀ ρ ∈ W, ρ ∈ v ∧ kap ρ = k := fun ρ hρ => Finset.mem_filter.mp hρ
  have hFle : ∀ ρ ∈ W, F ρ ≤ (analyticOrderNatAt f ρ : ℝ) * (c * (((2 : ℝ) ^ p)⁻¹) ^ k) := by
    intro ρ hρ
    obtain ⟨hρv, hk⟩ := hWv ρ hρ
    have hks := (kap_spec ρ).1
    rw [hk] at hks
    have := inv_pow_le hδ hp0 (hδZ ρ (hvZ ρ hρv)) k hks
    simp only [hF, div_eq_mul_one_div (analyticOrderNatAt f ρ : ℝ)]
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hWs : ∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ) ≤ L f A B ((2 : ℝ) ^ (k + 1)) := by
    refine jensen_bola h hcr (by positivity) W fun ρ hρ => ?_
    obtain ⟨_, hk⟩ := hWv ρ hρ
    have hks := (kap_spec ρ).2
    rw [hk] at hks
    rw [mem_closedBall_zero_iff]
    linarith
  have hcr0 : 0 ≤ c * (((2 : ℝ) ^ p)⁻¹) ^ k := by positivity
  calc ∑ ρ ∈ v with kap ρ = k, F ρ
      ≤ ∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ) * (c * (((2 : ℝ) ^ p)⁻¹) ^ k) :=
        Finset.sum_le_sum hFle
    _ = (∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ)) * (c * (((2 : ℝ) ^ p)⁻¹) ^ k) := by
        rw [Finset.sum_mul]
    _ ≤ L f A B ((2 : ℝ) ^ (k + 1)) * (c * (((2 : ℝ) ^ p)⁻¹) ^ k) :=
        mul_le_mul_of_nonneg_right hWs hcr0
    _ = gk f A B c p k := by unfold gk; ring

/-- **`Σ_{(ρ, j)} 1/|ρ|^p < ∞`** para `p > 3/2`. -/
theorem summable_pot (h : Ordem32 f) {p : ℝ} (hp : 3 / 2 < p) :
    Summable (fun q : ZMf f => 1 / ‖rf q‖ ^ p) := by
  rw [summable_sigma_of_nonneg (fun q => by
    have := Real.rpow_nonneg (norm_nonneg (rf q)) p
    positivity)]
  refine ⟨fun x => Summable.of_finite, ?_⟩
  convert soma_ordem_inv_pot h hp using 1
  funext x
  rw [tsum_fintype]
  show ∑ _b : Fin (analyticOrderNatAt f (x : ℂ)), 1 / ‖((x : Zf f) : ℂ)‖ ^ p = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem summable_sq (h : Ordem32 f) : Summable (fun q : ZMf f => 1 / ‖rf q‖ ^ 2) := by
  have := summable_pot h (p := 2) (by norm_num)
  refine this.congr fun q => ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

end ATK.HG

#print axioms ATK.HG.jensen_bola
#print axioms ATK.HG.summable_pot
#print axioms ATK.HG.summable_sq
