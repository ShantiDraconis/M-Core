import ATK.OSTransferencia
import Mathlib.Algebra.Order.Floor.Semiring

/-! Sparse late-time measurements in the original OS semigroup suffice
for the full gap. No time continuity, spectral measure representation,
or bounded spacing of the measurement times is assumed. -/
open scoped InnerProductSpace
open Set
namespace ATK.YMSparseTimeOS

/-- Discrete log-convexity gives a geometric lower bound from one
nonzero ratio; the zero initial case is handled separately below. -/
theorem logconvex_geometric_lower (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (h0 : 0 < a 0) (h1 : 0 < a 1)
    (hcv : ∀ n, a (n+1)^2 ≤ a n * a (n+2)) :
    ∀ n, a 0 * (a 1 / a 0)^n ≤ a n := by
  let q := a 1/a 0
  have hq : 0<q := div_pos h1 h0
  have hbase : q*a 0 = a 1 := by dsimp [q]; field_simp
  have hratio (n : ℕ) : 0 < a n ∧ q*a n ≤ a (n+1) := by
    induction n with
    | zero => exact ⟨h0,hbase.le⟩
    | succ n ih =>
      have hp : 0<a (n+1) :=
        (mul_pos hq ih.1).trans_le ih.2
      refine ⟨hp, (le_of_mul_le_mul_right ?_ ih.1)⟩
      calc
        (q*a (n+1))*a n = (q*a n)*a (n+1) := by ring
        _ ≤ a (n+1)^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right ih.2 hp.le
        _ ≤ a n*a (n+2) := hcv n
        _ = a (n+2)*a n := by ring
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a 0*(a 1/a 0)^(n+1) = q*(a 0*(a 1/a 0)^n) := by rw [pow_succ]; ring
      _ ≤ q*a n := mul_le_mul_of_nonneg_left ih hq.le
      _ ≤ a (n+1) := (hratio n).2

/-- Generic positive decreasing log-convex correlation. Testing any
unbounded subset of times suffices; no uniform spacing is required. -/
theorem sparse_decay_sharp (φ : ℝ → ℝ) (m C : ℝ)
    (hm : 0 ≤ m) (hC : 0 ≤ C)
    (hn : ∀ t ≥ 0, 0 ≤ φ t)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → φ t ≤ φ s)
    (hcv : ∀ s t, 0 ≤ s → 0 ≤ t →
      φ ((s+t)/2)^2 ≤ φ s*φ t)
    (hlate : ∀ B : ℝ, ∃ u : ℝ, B ≤ u ∧ φ u ≤ C*Real.exp (-(m*u)))
    (t : ℝ) (ht : 0 ≤ t) :
    φ t ≤ φ 0*Real.exp (-(m*t)) := by
  rcases ht.eq_or_lt with he | htpos
  · subst t; simp
  rcases (hn 0 le_rfl).eq_or_lt with hz | hpos
  · rw [← hz,zero_mul]
    have hh := hmono 0 t le_rfl htpos.le
    rwa [← hz] at hh
  by_contra! hfail
  let E := Real.exp (-(m*t))
  have hE : 0<E := Real.exp_pos _
  have hf : 0<φ t := (mul_pos hpos hE).trans hfail
  let q := φ t/(φ 0*E)
  have hq : 1<q := (one_lt_div (mul_pos hpos hE)).mpr hfail
  have hratio : φ t/φ 0 = q*E := by
    dsimp [q]
    field_simp [hpos.ne',hE.ne']
  let a : ℕ → ℝ := fun k => φ ((k:ℝ)*t)
  have ha (k : ℕ) : 0≤a k := hn _ (by positivity)
  have h0 : a 0 = φ 0 := by simp [a]
  have h1 : a 1 = φ t := by simp [a]
  have hcv' (k : ℕ) : a (k+1)^2 ≤ a k*a (k+2) := by
    have hh := hcv ((k:ℝ)*t) (((k:ℝ)+2)*t) (by positivity) (by positivity)
    dsimp [a]
    push_cast
    convert hh using 2 <;> ring
  have hg := logconvex_geometric_lower a ha (by rwa [h0]) (by rwa [h1]) hcv'
  obtain ⟨N,hN⟩ := exists_nat_gt (C*Real.exp (m*t)/(φ 0*(q-1)))
  obtain ⟨u,hu,hbound⟩ := hlate ((N:ℝ)*t)
  have hu0 : 0≤u := (by positivity : 0≤(N:ℝ)*t).trans hu
  let k : ℕ := ⌊u/t⌋₊+1
  have hk1 : u ≤ (k:ℝ)*t := by
    have hfloor := Nat.lt_floor_add_one (u/t)
    have hh := (div_lt_iff₀ htpos).mp hfloor
    simpa [k] using hh.le
  have hk2 : (k:ℝ)*t ≤ u+t := by
    have hfloor := Nat.floor_le (div_nonneg hu0 htpos.le)
    have hh := (le_div_iff₀ htpos).mp hfloor
    dsimp [k]
    push_cast
    linarith
  have hNk : N ≤ k := by
    exact_mod_cast (le_of_mul_le_mul_right (hu.trans hk1) htpos)
  have hlow := hg k
  rw [h0,h1,hratio,mul_pow] at hlow
  have hEpow : E^k = Real.exp (-(m*((k:ℝ)*t))) := by
    dsimp [E]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have he : Real.exp (-(m*u)) ≤ Real.exp (m*t)*E^k := by
    rw [hEpow,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hp := mul_le_mul_of_nonneg_left hk2 hm
    linarith
  have hupper : φ 0*q^k*E^k ≤ C*Real.exp (m*t)*E^k := by
    calc
      _ = φ 0*(q^k*E^k) := by ring
      _ ≤ a k := hlow
      _ ≤ φ u := hmono u _ hu0 hk1
      _ ≤ C*Real.exp (-(m*u)) := hbound
      _ ≤ C*(Real.exp (m*t)*E^k) := mul_le_mul_of_nonneg_left he hC
      _ = _ := by ring
  have hb := le_of_mul_le_mul_right hupper (pow_pos hE _)
  have hq1 : 0≤q-1 := by linarith
  have hBern : 1+(N:ℝ)*(q-1) ≤ q^N := by
    simpa using one_add_mul_le_pow (a := q-1) (by linarith) N
  have hpow := pow_le_pow_right₀ hq.le hNk
  have hB := mul_le_mul_of_nonneg_left (hBern.trans hpow) hpos.le
  have hN' := (div_lt_iff₀ (mul_pos hpos (by linarith : 0<q-1))).mp hN
  nlinarith [hB,hb]

#print axioms logconvex_geometric_lower
#print axioms sparse_decay_sharp

section NativeOS
open ATK.OSTransferencia
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (D : DadosOS V)

noncomputable def correlation (w : D.Hil) (t : ℝ) : ℝ :=
  (⟪w,D.P t w⟫_ℂ).re

theorem correlation_norm (w : D.Hil) (t : ℝ) (ht : 0≤t) :
    correlation D w t = ‖D.P (t/2) w‖^2 := by
  unfold correlation
  have he : D.P t = (D.P (t/2)).comp (D.P (t/2)) := by
    rw [← D.P_add _ _ (by linarith) (by linarith)]; congr 1; ring
  rw [he,ContinuousLinearMap.comp_apply,← D.P_symm _ (by linarith)]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem correlation_antitone (w : D.Hil) (s t : ℝ) (hs : 0≤s) (hst : s≤t) :
    correlation D w t ≤ correlation D w s := by
  rw [correlation_norm D w t (hs.trans hst),correlation_norm D w s hs]
  have e : D.P (t/2) = (D.P ((t-s)/2)).comp (D.P (s/2)) := by
    rw [← D.P_add _ _ (by linarith) (by linarith)]
    congr 1
    ring
  rw [e,ContinuousLinearMap.comp_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (D.norm_P_le _ (by linarith) _) 2

theorem correlation_midpoint_logconvex (w : D.Hil) (s t : ℝ) (hs : 0≤s) (ht : 0≤t) :
    correlation D w ((s+t)/2)^2 ≤ correlation D w s * correlation D w t := by
  have e : D.P ((s+t)/2) = (D.P (s/2)).comp (D.P (t/2)) := by
    rw [← D.P_add _ _ (by positivity) (by positivity)]
    congr 1
    ring
  have h₁ : correlation D w ((s+t)/2) ≤ ‖D.P (s/2) w‖*‖D.P (t/2) w‖ := by
    unfold correlation
    rw [e,ContinuousLinearMap.comp_apply,← D.P_symm _ (by positivity)]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h₂ : 0≤correlation D w ((s+t)/2) := D.P_pos _ (by positivity) _
  calc
    _ ≤ (‖D.P (s/2) w‖*‖D.P (t/2) w‖)^2 := pow_le_pow_left₀ h₂ h₁ 2
    _ = _ := by rw [mul_pow,← correlation_norm D w s hs,← correlation_norm D w t ht]

/-- The native reconstructed Hilbert semigroup has exact sharp rate
from arbitrarily late measurements of its own connected correlations. -/
theorem native_sparse_correlation_sharp (w : D.Hil) (m C : ℝ)
    (hm : 0≤m) (hC : 0≤C)
    (hlate : ∀ B : ℝ, ∃ u : ℝ, B≤u ∧
      correlation D w u ≤ C*Real.exp (-(m*u)))
    (t : ℝ) (ht : 0≤t) :
    correlation D w t ≤ correlation D w 0*Real.exp (-(m*t)) :=
  sparse_decay_sharp _ m C hm hC (fun s hs => D.P_pos s hs w)
    (correlation_antitone D w) (correlation_midpoint_logconvex D w) hlate t ht

/-- Reproduce the original OS consumer without requiring a finite
measurement at each physical time.  Each observable may have its own
arbitrarily sparse late-time sequence and prefactor. -/
theorem os_gap_of_arbitrarily_late_measurements
    (m : ℝ) (hm : 0≤m)
    (hfamily : ∀ f : V, ∃ C : ℝ, 0≤C ∧ ∀ B : ℝ, ∃ u : ℝ, B≤u ∧
      ‖D.B f (D.S u f)-D.B f D.Ω*D.B D.Ω f‖ ≤ C*Real.exp (-(m*u)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ=0) (t : ℝ) (ht : 0≤t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  set e : D.Hil := D.ι D.Ω with he
  set Pr : D.Hil → D.Hil := fun x => x-⟪e,x⟫_ℂ • e with hPr
  set A : Set D.Hil := Pr '' Set.range D.ι with hA
  have hdec : ∀ z∈A, ∃ C, ∀ s, 0≤s →
      (⟪z,D.P s z⟫_ℂ).re ≤ C*Real.exp (-(m*s)) := by
    rintro z ⟨_,⟨f,rfl⟩,rfl⟩
    let c := D.B D.Ω f
    have hz : Pr (D.ι f)=D.ι (f-c • D.Ω) := by
      simp only [hPr]
      rw [he,D.inner_ι,D.ι_sub,D.ι_smul]
    have hcorr (s : ℝ) (hs : 0≤s) :
        ⟪Pr (D.ι f),D.P s (Pr (D.ι f))⟫_ℂ =
          D.B f (D.S s f)-D.B f D.Ω*D.B D.Ω f := by
      have hΩf : D.B D.Ω (D.S s f)=c := by
        rw [D.S_symm s hs,D.S_Ω s hs]
      rw [hz,D.P_ι hs,D.inner_ι,map_sub,map_smul,D.S_Ω s hs,
        D.B_sub_left,D.B_sub_right,D.B_sub_right,D.smul_left,D.smul_left,
        D.B_smul_right,D.B_smul_right,D.B_ΩΩ,hΩf]
      ring
    obtain ⟨C,hC,hmeasure⟩ := hfamily f
    refine ⟨correlation D (Pr (D.ι f)) 0,fun s hs => ?_⟩
    apply native_sparse_correlation_sharp D (Pr (D.ι f)) m C hm hC _ s hs
    intro B
    obtain ⟨u,hu,hb⟩ := hmeasure (max B 0)
    refine ⟨u,(le_max_left _ _).trans hu,?_⟩
    unfold correlation
    rw [hcorr u ((le_max_right _ _).trans hu)]
    exact (Complex.re_le_norm _).trans hb
  have hPrc : Continuous Pr := by simp only [hPr]; fun_prop
  have hwPr : Pr w=w := by simp only [hPr,hw,zero_smul,sub_zero]
  have hmem : w∈closure A := by
    have h₁ : Pr '' closure (Set.range D.ι) ⊆ closure A :=
      image_closure_subset_closure_image hPrc
    rw [(D.denseRange_ι).closure_range] at h₁
    exact h₁ ⟨w,Set.mem_univ _,hwPr⟩
  exact ATK.OSLacuna.lacuna_de_decaimento (D.P_zero) (D.P_add) (D.P_symm)
    hdec w hmem t ht

#print axioms correlation_norm
#print axioms correlation_antitone
#print axioms correlation_midpoint_logconvex
#print axioms native_sparse_correlation_sharp
#print axioms os_gap_of_arbitrarily_late_measurements
end NativeOS
end ATK.YMSparseTimeOS
