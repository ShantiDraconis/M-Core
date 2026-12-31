import ATK.ZetaStrip

/-!
# Bohr–Landau, passo 2 — Euler–Maclaurin de primeira ordem para `N` geral

Para `0 < Re s`, `s ≠ 1` e `N ≥ 1`:

  **`ζ(s) = Σ_{n=1}^{N} n^{−s} + N^{1−s}/(s−1) − s·I_N(s)`**, `I_N(s) = ∫_N^∞ t^{−s−1} {t} dt`.

O caso `N = 1` sai de `ATK.ZetaStrip.H_eq_zeta`; o passo `N → N+1` é o cálculo exato da integral
num degrau `(N, N+1]`, onde `{t} = t − N`.
-/

open Complex Set MeasureTheory intervalIntegral

namespace ATK.BLEulerMaclaurin

open ATK.ZetaStrip

/-- A cauda `I_N(s) = ∫_N^∞ t^{−s−1} {t} dt`. -/
noncomputable def cauda (N : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ)

theorem integrableOn_cauda {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ)) (Ioi a) :=
  (integrableOn_cpow_mul_fract hs).mono_set (Ioi_subset_Ioi ha)

/-- A integral num degrau `(N, N+1]`. -/
theorem degrau {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    ∫ t in Ioc (N : ℝ) (N + 1), (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ) =
      (((N : ℂ) + 1) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
        ((N : ℂ) / s) * (((N : ℂ) + 1) ^ (-s) - (N : ℂ) ^ (-s)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hle : (N : ℝ) ≤ N + 1 := by linarith
  rw [← intervalIntegral.integral_of_le hle]
  have hcongr : ∀ᵐ t ∂volume, t ∈ Set.uIoc (N : ℝ) (N + 1) →
      (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ) =
        (t : ℂ) ^ (-s) - (N : ℂ) * (t : ℂ) ^ (-s - 1) := by
    have hfin : ∀ᵐ t ∂volume, t ≠ (N : ℝ) + 1 := by
      have : volume ({(N : ℝ) + 1} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr this] with t ht
      simpa using ht
    filter_upwards [hfin] with t hne ht
    rw [Set.uIoc_of_le hle] at ht
    have htlt : t < N + 1 := lt_of_le_of_ne ht.2 hne
    have hfl : ⌊t⌋ = (N : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨ht.1.le, htlt⟩
    have hfr : Int.fract t = t - N := by
      rw [Int.fract, hfl]; push_cast; ring
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (hN0.trans ht.1).ne'
    have hpow : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s - 1) * (t : ℂ) := by
      rw [show -s = (-s - 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]; ring_nf
    rw [hfr, hpow]; push_cast; ring
  rw [intervalIntegral.integral_congr_ae hcongr]
  have h0 : (0 : ℝ) ∉ Set.uIcc (N : ℝ) (N + 1) := by
    rw [Set.uIcc_of_le hle]; intro h; linarith [h.1]
  have i1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s)) volume (N : ℝ) (N + 1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr h0)
  have i2 : IntervalIntegrable (fun t : ℝ => (N : ℂ) * (t : ℂ) ^ (-s - 1)) volume (N : ℝ) (N + 1) :=
    (intervalIntegral.intervalIntegrable_cpow (Or.inr h0)).const_mul _
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    integral_cpow (Or.inr ⟨by intro h; apply hs1; linear_combination -h, h0⟩),
    integral_cpow (Or.inr ⟨by intro h; apply hs0; linear_combination -h, h0⟩)]
  have e1 : -s + 1 = 1 - s := by ring
  have e2 : -s - 1 + 1 = -s := by ring
  rw [e1, e2]
  push_cast
  have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-- `I_N = ∫_{(N, N+1]} + I_{N+1}`. -/
theorem cauda_split {s : ℂ} (hs : 0 < s.re) (N : ℕ) (hN : 1 ≤ N) :
    cauda N s = (∫ t in Ioc (N : ℝ) (N + 1), (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ)) +
      cauda (N + 1) s := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hint := integrableOn_cauda hs hN1
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self)
    (hint.mono_set (Ioi_subset_Ioi (by linarith : (N : ℝ) ≤ N + 1)))
  rw [Ioc_union_Ioi_eq_Ioi (by linarith : (N : ℝ) ≤ N + 1)] at hu
  unfold cauda
  rw [hu]
  push_cast
  rfl

/-- **Euler–Maclaurin**: `ζ(s) = Σ_{n<N} (n+1)^{−s} + N^{1−s}/(s−1) − s·I_N(s)`. -/
theorem zeta_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    riemannZeta s = (∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s)) +
      (N : ℂ) ^ (1 - s) / (s - 1) - s * cauda N s := by
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  induction N, hN using Nat.le_induction with
  | base =>
    have hH := H_eq_zeta hs hs1
    rw [H_eq_integral] at hH
    have hc : cauda 1 s = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ((Int.fract t : ℝ) : ℂ) := by
      unfold cauda; simp
    rw [hc, hH]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, one_cpow,
      Nat.cast_one]
    field_simp
    ring
  | succ N hN ih =>
    rw [ih, cauda_split hs N hN, degrau hs0 hs1 N hN, Finset.sum_range_succ]
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hN1c : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (show N + 1 ≠ 0 by omega)
    have hA : ((N : ℂ) + 1) ^ (1 - s) = ((N : ℂ) + 1) * ((N : ℂ) + 1) ^ (-s) := by
      rw [show 1 - s = 1 + -s by ring, cpow_add _ _ hN1c, cpow_one]
    have hB : (N : ℂ) ^ (1 - s) = (N : ℂ) * (N : ℂ) ^ (-s) := by
      rw [show 1 - s = 1 + -s by ring, cpow_add _ _ hNc, cpow_one]
    have hcast : ((N + 1 : ℕ) : ℂ) = (N : ℂ) + 1 := by push_cast; ring
    rw [hcast, hA, hB]
    have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    field_simp
    ring

end ATK.BLEulerMaclaurin

#print axioms ATK.BLEulerMaclaurin.degrau
#print axioms ATK.BLEulerMaclaurin.cauda_split
#print axioms ATK.BLEulerMaclaurin.zeta_eq
#print axioms ATK.BLEulerMaclaurin.integrableOn_cauda

/-! ## Exact eta tail by the parity of reciprocal cells

The paired alternating sum has no separate Euler–Maclaurin main-term error.
The change of scale N → 2N retains the entire signed complex tail. -/
namespace ATK.BLEulerMaclaurin
open Complex Set MeasureTheory Filter Topology

noncomputable def etaFactor (s : ℂ) : ℂ := 1 - (2:ℂ) ^ (1-s)
noncomputable def dirichletPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, ((n : ℂ)+1)^(-s)

noncomputable def etaPaired (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, (((2*n+1 : ℕ):ℂ)^(-s) - ((2*n+2 : ℕ):ℂ)^(-s))

noncomputable def parityKernel (t : ℝ) : ℝ := 2*Int.fract (t/2) - Int.fract t

theorem parityKernel_exact (t : ℝ) : parityKernel t = 0 ∨ parityKernel t = 1 := by
  obtain ⟨z,hz⟩ := Int.fract_mul_natCast (t/2) 2
  norm_num at hz
  have hh : parityKernel t = (z:ℝ) := by unfold parityKernel; linarith
  have h1 : (-1:ℝ) < z := by
    rw [←hh]
    unfold parityKernel
    linarith [Int.fract_nonneg (t/2),Int.fract_lt_one t]
  have h2 : (z:ℝ) < 2 := by
    rw [←hh]
    unfold parityKernel
    linarith [Int.fract_lt_one (t/2), Int.fract_nonneg t]
  have h1z : (-1:ℤ) < z := by exact_mod_cast h1
  have h2z : z < (2:ℤ) := by exact_mod_cast h2
  have he : z=0 ∨ z=1 := by omega
  rcases he with h|h <;> simp [hh,h]

theorem parityKernel_bounds (t : ℝ) : 0 ≤ parityKernel t ∧ parityKernel t ≤ 1 := by
  rcases parityKernel_exact t with h|h <;> rw [h] <;> norm_num

theorem etaPaired_eq_difference (N : ℕ) (s : ℂ) :
    etaPaired N s = dirichletPartial (2*N) s - (2:ℂ)^(1-s)*dirichletPartial N s := by
  induction N with
  | zero => simp [etaPaired,dirichletPartial]
  | succ N ih =>
    unfold etaPaired dirichletPartial at *
    rw [Finset.sum_range_succ,ih,show 2*(N+1)=2*N+1+1 by omega,
      Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    have hn : (0:ℝ) < (N:ℝ)+1 := by positivity
    have he : (((2*N+2:ℕ):ℂ)^(-s)) =
        (2:ℂ)^(-s)*((N:ℂ)+1)^(-s) := by
      rw [show ((2*N+2:ℕ):ℂ) = ((2:ℝ):ℂ)*(((N:ℝ)+1):ℂ) by push_cast; ring]
      simpa only [Complex.ofReal_natCast,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat] using
        (Complex.mul_cpow_ofReal_nonneg (a:=2) (b:=(N:ℝ)+1) (by norm_num) hn.le (-s))
    rw [he]
    have hr : (2:ℂ)^(1-s) = 2*(2:ℂ)^(-s) := by
      rw [show (1-s:ℂ)=1+(-s) by ring,Complex.cpow_add _ _ (by norm_num),cpow_one]
    rw [hr]
    push_cast at he ⊢
    ring_nf at he ⊢
    rw [he]
    ring

/-- The two main corrections N^(1−s)/(s−1) cancel identically. -/
theorem etaPaired_exact_error {s : ℂ} (hs : 0<s.re) (hs1 : s≠1)
    (N : ℕ) (hN : 1≤N) :
    etaFactor s * riemannZeta s - etaPaired N s =
      s*((2:ℂ)^(1-s)*cauda N s-cauda (2*N) s) := by
  have h2N : 1≤2*N := by omega
  have h1 := zeta_eq hs hs1 N hN
  have h2 := zeta_eq hs hs1 (2*N) h2N
  change riemannZeta s = dirichletPartial N s +
    (N:ℂ)^(1-s)/(s-1)-s*cauda N s at h1
  change riemannZeta s = dirichletPartial (2*N) s +
    ((2*N:ℕ):ℂ)^(1-s)/(s-1)-s*cauda (2*N) s at h2
  have he : (((2*N:ℕ):ℂ))^(1-s) = (2:ℂ)^(1-s)*(N:ℂ)^(1-s) := by
    rw [show ((2*N:ℕ):ℂ) = ((2:ℝ):ℂ)*((N:ℝ):ℂ) by push_cast; ring]
    rw [Complex.mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg N)]
    norm_num
  rw [he] at h2
  rw [etaPaired_eq_difference,etaFactor]
  have hd : s-1≠0 := sub_ne_zero.mpr hs1
  linear_combination h2 - (2:ℂ)^(1-s)*h1
  <;> field_simp [hd] <;> ring

/-- Exact untruncated Mellin tail bound for the original zeta remainder. -/
theorem cauda_norm_bound {s : ℂ} (hs : 0<s.re) (N : ℕ) (hN : 1≤N) :
    ‖cauda N s‖ ≤ (N:ℝ)^(-s.re)/s.re := by
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  unfold cauda
  have hi : IntegrableOn (fun t:ℝ => t^(-s.re-1)) (Ioi (N:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hp
  refine (MeasureTheory.norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0<t := hp.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
    simp only [sub_re,neg_re,one_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (Int.fract_lt_one t).le
  · rw [integral_Ioi_rpow_of_lt (by linarith) hp,show -s.re-1+1 = -s.re by ring]
    field_simp [hs.ne']

/-- The scaling change preserves the signed fractional-part tail exactly. -/
noncomputable def scaledHalfTail (N : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioi ((2*N:ℕ):ℝ), (t:ℂ)^(-s-1) * ((Int.fract (t/2):ℝ):ℂ)

theorem eta_scaled_tail (N : ℕ) (s : ℂ) (hN : 1≤N) :
    (2:ℂ)^(1-s)*cauda N s = 2*scaledHalfTail N s := by
  let g : ℝ → ℂ := Set.indicator (Ioi ((2*N:ℕ):ℝ))
    (fun t => (t:ℂ)^(-s-1)*((Int.fract (t/2):ℝ):ℂ))
  have hg := Measure.integral_comp_mul_left g (2:ℝ)
  have he : (fun x:ℝ => g (2*x)) =
    fun x => (2:ℂ)^(-s-1)*Set.indicator (Ioi (N:ℝ))
      (fun t => (t:ℂ)^(-s-1)*((Int.fract t:ℝ):ℂ)) x := by
    funext x
    have eqmem : 2*x ∈ Ioi ((2*N:ℕ):ℝ) ↔ x ∈ Ioi (N:ℝ) := by
      simp only [mem_Ioi,Nat.cast_mul,Nat.cast_ofNat]
      constructor <;> intro h <;> linarith
    by_cases hx : x ∈ Ioi (N:ℝ)
    · have hx0 : 0≤x := le_trans (Nat.cast_nonneg N) hx.le
      unfold g
      rw [Set.indicator_of_mem (eqmem.mpr hx),Set.indicator_of_mem hx,
        show 2*x/2=x by ring,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by norm_num) hx0]
      norm_num
      ring
    · unfold g
      rw [Set.indicator_of_notMem (fun hm => hx (eqmem.mp hm)),Set.indicator_of_notMem hx]
      simp
  rw [he,MeasureTheory.integral_const_mul,MeasureTheory.integral_indicator measurableSet_Ioi] at hg
  unfold g at hg
  rw [MeasureTheory.integral_indicator measurableSet_Ioi] at hg
  change (2:ℂ)^(-s-1)*cauda N s = |(2:ℝ)⁻¹| • scaledHalfTail N s at hg
  have hp : (2:ℂ)^(1-s) = 4*(2:ℂ)^(-s-1) := by
    rw [show (1-s:ℂ)=2+(-s-1) by ring,Complex.cpow_add _ _ (by norm_num)]
    norm_num
  rw [hp]
  norm_num [Complex.real_smul] at hg
  linear_combination 4*hg

noncomputable def etaParityTail (N : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioi ((2*N:ℕ):ℝ), (t:ℂ)^(-s-1)*(parityKernel t:ℂ)

theorem etaParityTail_norm_bound {s : ℂ} (hs : 0<s.re) (N : ℕ) (hN : 1≤N) :
    ‖etaParityTail N s‖ ≤ ((2*N:ℕ):ℝ)^(-s.re)/s.re := by
  have hp : (0:ℝ)<((2*N:ℕ):ℝ) := by exact_mod_cast (show 0<2*N by omega)
  unfold etaParityTail
  have hi : IntegrableOn (fun t:ℝ => t^(-s.re-1)) (Ioi ((2*N:ℕ):ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hp
  refine (MeasureTheory.norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0<t := hp.trans ht
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (parityKernel_bounds t).1]
    simp only [sub_re,neg_re,one_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (parityKernel_bounds t).2
  · rw [integral_Ioi_rpow_of_lt (by linarith) hp,show -s.re-1+1 = -s.re by ring]
    field_simp [hs.ne']

theorem etaParityTail_eq {s : ℂ} (hs : 0<s.re) (N : ℕ) (hN : 1≤N) :
    etaParityTail N s = 2*scaledHalfTail N s-cauda (2*N) s := by
  have hp : (0:ℝ)<((2*N:ℕ):ℝ) := by exact_mod_cast (show 0<2*N by omega)
  have h1 : IntegrableOn (fun t : ℝ => (t:ℂ)^(-s-1)*((Int.fract (t/2):ℝ):ℂ))
      (Ioi ((2*N:ℕ):ℝ)) := by
    refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt (a:= -s-1)
      (by simp only [sub_re,neg_re,one_re];linarith) hp) ?_ ?_
    · exact ((Complex.measurable_ofReal.pow_const _).mul
        (Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_id.div_const 2)))).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg (t/2))]
        exact mul_le_of_le_one_right (norm_nonneg _) (Int.fract_lt_one _).le
  have h2 := integrableOn_cauda hs (a:=((2*N:ℕ):ℝ)) (by exact_mod_cast (show 1≤2*N by omega))
  unfold etaParityTail scaledHalfTail cauda
  rw [← MeasureTheory.integral_const_mul,← MeasureTheory.integral_sub (h1.const_mul 2) h2]
  congr 1
  funext t
  unfold parityKernel
  push_cast
  ring

/-- True alternating tail on every finite even cutoff, with sharp
parity kernel bounded by one. No separate real or imaginary errors. -/
theorem etaPaired_tail_exact {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) (N : ℕ) (hN : 1≤N) :
    etaFactor s*riemannZeta s-etaPaired N s = s*etaParityTail N s := by
  rw [etaPaired_exact_error hs hs1 N hN,eta_scaled_tail N s hN,etaParityTail_eq hs N hN]

theorem etaPaired_tail_bound {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) (N : ℕ) (hN : 1≤N) :
    ‖etaFactor s*riemannZeta s-etaPaired N s‖ ≤
      ‖s‖*((2*N:ℕ):ℝ)^(-s.re)/s.re := by
  rw [etaPaired_tail_exact hs hs1 N hN,norm_mul]
  calc _ ≤ ‖s‖*(((2*N:ℕ):ℝ)^(-s.re)/s.re) :=
      mul_le_mul_of_nonneg_left (etaParityTail_norm_bound hs N hN) (norm_nonneg _)
    _ = _ := by ring

/-- A nontrivial zero must pass the finite complex tail test, not just one
coordinate. This is an unconditional restriction, not RH. -/
theorem etaPaired_zero_test {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) (hz : riemannZeta s=0)
    (N : ℕ) (hN : 1≤N) :
    ‖etaPaired N s‖ ≤ ‖s‖*((2*N:ℕ):ℝ)^(-s.re)/s.re := by
  simpa [hz] using etaPaired_tail_bound hs hs1 N hN

#print axioms parityKernel_exact
#print axioms parityKernel_bounds
#print axioms etaPaired_eq_difference
#print axioms etaPaired_exact_error
#print axioms cauda_norm_bound
#print axioms eta_scaled_tail
#print axioms etaParityTail_norm_bound
#print axioms etaParityTail_eq
#print axioms etaPaired_tail_exact
#print axioms etaPaired_tail_bound
#print axioms etaPaired_zero_test
end ATK.BLEulerMaclaurin

namespace ATK.BLEulerMaclaurin
open Complex Set MeasureTheory Filter Topology

/-- The first unit cell of the even-cutoff parity kernel is exactly null.
This uses the origin of the zero, not an approximation. -/
theorem parityKernel_zero_even_cell (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioo ((2*N:ℕ):ℝ) (((2*N+1:ℕ):ℝ))) :
    parityKernel t = 0 := by
  have htlo : 2*(N:ℝ) < t := by exact_mod_cast ht.1
  have hthi : t < 2*(N:ℝ)+1 := by exact_mod_cast ht.2
  have hft : ⌊t⌋ = (2*(N:ℤ)) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨htlo.le,hthi⟩
  have hfhalf : ⌊t/2⌋ = (N:ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  unfold parityKernel Int.fract
  rw [hft,hfhalf]
  push_cast
  ring

theorem etaParityTail_start_next {s : ℂ} (hs : 0<s.re) (N : ℕ) (hN : 1≤N) :
    etaParityTail N s =
      ∫ t in Ioi (((2*N+1:ℕ):ℝ)), (t:ℂ)^(-s-1)*(parityKernel t:ℂ) := by
  have hp : (0:ℝ)<((2*N:ℕ):ℝ) := by exact_mod_cast (show 0<2*N by omega)
  have hi : IntegrableOn (fun t:ℝ => (t:ℂ)^(-s-1)*(parityKernel t:ℂ))
      (Ioi ((2*N:ℕ):ℝ)) := by
    refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt (a:= -s-1)
      (by simp only [sub_re,neg_re,one_re];linarith) hp) ?_ ?_
    · unfold parityKernel
      exact ((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp
        ((measurable_const.mul (measurable_fract.comp (measurable_id.div_const 2))).sub measurable_fract))).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (parityKernel_bounds t).1]
        exact mul_le_of_le_one_right (norm_nonneg _) (parityKernel_bounds t).2
  have hle : ((2*N:ℕ):ℝ) ≤ ((2*N+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ (2*N))
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hle))
  rw [Ioc_union_Ioi_eq_Ioi hle] at hu
  unfold etaParityTail
  rw [hu,integral_Ioc_eq_integral_Ioo]
  have hz : (∫ t in Ioo ((2*N:ℕ):ℝ) ((2*N+1:ℕ):ℝ),
      (t:ℂ)^(-s-1)*(parityKernel t:ℂ)) = 0 := by
    calc _ = ∫ t in Ioo ((2*N:ℕ):ℝ) ((2*N+1:ℕ):ℝ), (0:ℂ) :=
        setIntegral_congr_fun measurableSet_Ioo (fun t ht => by rw [parityKernel_zero_even_cell N ht]; simp)
      _ = 0 := by simp
  rw [hz,zero_add]

theorem etaPaired_tail_bound_next {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) (N : ℕ) (hN : 1≤N) :
    ‖etaFactor s*riemannZeta s-etaPaired N s‖ ≤
      ‖s‖*((2*N+1:ℕ):ℝ)^(-s.re)/s.re := by
  rw [etaPaired_tail_exact hs hs1 N hN,norm_mul,etaParityTail_start_next hs N hN]
  have hp : (0:ℝ)<((2*N+1:ℕ):ℝ) := by positivity
  have hi : IntegrableOn (fun t:ℝ => t^(-s.re-1)) (Ioi ((2*N+1:ℕ):ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hp
  have hbound : ‖∫ t in Ioi ((2*N+1:ℕ):ℝ), (t:ℂ)^(-s-1)*(parityKernel t:ℂ)‖ ≤
      ((2*N+1:ℕ):ℝ)^(-s.re)/s.re := by
    refine (MeasureTheory.norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0<t := hp.trans ht
      rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (parityKernel_bounds t).1]
      simp only [sub_re,neg_re,one_re]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (parityKernel_bounds t).2
    · rw [integral_Ioi_rpow_of_lt (by linarith) hp,show -s.re-1+1 = -s.re by ring]
      field_simp [hs.ne']
  calc _ ≤ ‖s‖*(((2*N+1:ℕ):ℝ)^(-s.re)/s.re) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = _ := by ring

theorem etaPaired_im_tail_bound {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) (N : ℕ) (hN : 1≤N) :
    |(etaFactor s*riemannZeta s-etaPaired N s).im| ≤
      ‖s‖*((2*N+1:ℕ):ℝ)^(-s.re)/s.re :=
  (Complex.abs_im_le_norm _).trans (etaPaired_tail_bound_next hs hs1 N hN)

theorem etaPaired_re_tail_bound {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) (N : ℕ) (hN : 1≤N) :
    |(etaFactor s*riemannZeta s-etaPaired N s).re| ≤
      ‖s‖*((2*N+1:ℕ):ℝ)^(-s.re)/s.re :=
  (Complex.abs_re_le_norm _).trans (etaPaired_tail_bound_next hs hs1 N hN)

theorem etaPaired_zero_test_next {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) (hz : riemannZeta s=0)
    (N : ℕ) (hN : 1≤N) :
    ‖etaPaired N s‖ ≤ ‖s‖*((2*N+1:ℕ):ℝ)^(-s.re)/s.re := by
  simpa [hz] using etaPaired_tail_bound_next hs hs1 N hN

#print axioms parityKernel_zero_even_cell
#print axioms etaParityTail_start_next
#print axioms etaPaired_tail_bound_next
#print axioms etaPaired_im_tail_bound
#print axioms etaPaired_re_tail_bound
#print axioms etaPaired_zero_test_next
end ATK.BLEulerMaclaurin

namespace ATK.BLEulerMaclaurin
open Complex Set MeasureTheory Filter Topology

theorem etaFactor_ne_zero_of_strip {s : ℂ} (hs : s.re<1) :
    etaFactor s≠0 := by
  unfold etaFactor
  intro he
  have h1 : (2:ℂ)^(1-s)=1 := (sub_eq_zero.mp he).symm
  have hn := congrArg norm h1
  change ‖((2:ℝ):ℂ)^(1-s)‖=‖(1:ℂ)‖ at hn
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num),norm_one,sub_re,one_re] at hn
  have hp := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (show 0<1-s.re by linarith)
  linarith

noncomputable def etaTailBudget (N : ℕ) (s : ℂ) : ℝ :=
  ‖s‖*((2*N+1:ℕ):ℝ)^(-s.re)/s.re

theorem etaTailBudget_tendsto {s : ℂ} (hs : 0<s.re) :
    Tendsto (fun N => etaTailBudget N s) atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ => ((2*N+1:ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro N
    exact_mod_cast (show N≤2*N+1 by omega)
  have ht : Tendsto (fun N : ℕ => ((2*N+1:ℕ):ℝ)^(-s.re)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp hN
  unfold etaTailBudget
  have hc := (ht.const_mul ‖s‖).div_const s.re
  simpa using hc

/-- The finite paired eta inequalities at every cutoff characterize the
actual zeros in the open strip, with the exact certified tail budget.
One finite violation excludes a candidate; a finite pass is not a proof. -/
theorem zeta_zero_iff_all_eta_tests {s : ℂ} (hs : 0<s.re) (hs' : s.re<1) :
    riemannZeta s=0 ↔ ∀ N : ℕ, 1≤N → ‖etaPaired N s‖ ≤ etaTailBudget N s := by
  have hs1 : s≠1 := by
    intro h
    rw [h,one_re] at hs'
    exact lt_irrefl _ hs'
  constructor
  · intro hz N hN
    exact etaPaired_zero_test_next hs hs1 hz N hN
  · intro h
    have hlim : Tendsto (fun N => 2*etaTailBudget N s) atTop (𝓝 0) := by
      simpa using (etaTailBudget_tendsto hs).const_mul (2:ℝ)
    have hbound : ∀ᶠ N : ℕ in atTop, ‖etaFactor s*riemannZeta s‖ ≤ 2*etaTailBudget N s := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hh := etaPaired_tail_bound_next hs hs1 N hN
      change ‖etaFactor s*riemannZeta s-etaPaired N s‖ ≤ etaTailBudget N s at hh
      calc ‖etaFactor s*riemannZeta s‖ =
          ‖(etaFactor s*riemannZeta s-etaPaired N s)+etaPaired N s‖ := by rw [sub_add_cancel]
        _ ≤ ‖etaFactor s*riemannZeta s-etaPaired N s‖+‖etaPaired N s‖ := norm_add_le _ _
        _ ≤ 2*etaTailBudget N s := by linarith [h N hN]
    have hz : ‖etaFactor s*riemannZeta s‖ ≤ 0 := ge_of_tendsto hlim hbound
    have hn : etaFactor s*riemannZeta s=0 := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
    exact (mul_eq_zero.mp hn).resolve_left (etaFactor_ne_zero_of_strip hs')

#print axioms etaFactor_ne_zero_of_strip
#print axioms etaTailBudget_tendsto
#print axioms zeta_zero_iff_all_eta_tests
end ATK.BLEulerMaclaurin

namespace ATK.BLEulerMaclaurin
open Complex Filter Topology

noncomputable def etaEnergy (N : ℕ) (s : ℂ) : ℝ := ‖etaPaired N s‖^2
noncomputable def etaEnergyLimit (s : ℂ) : ℝ := ‖etaFactor s*riemannZeta s‖^2

theorem etaPaired_tendsto {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) :
    Tendsto (fun N => etaPaired N s) atTop (𝓝 (etaFactor s*riemannZeta s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (etaTailBudget_tendsto hs)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [norm_sub_rev]
  exact etaPaired_tail_bound_next hs hs1 N hN

theorem etaEnergy_tendsto {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) :
    Tendsto (fun N => etaEnergy N s) atTop (𝓝 (etaEnergyLimit s)) :=
  ((etaPaired_tendsto hs hs1).norm).pow 2

theorem etaEnergy_components (N : ℕ) (s : ℂ) :
    etaEnergy N s = (etaPaired N s).re^2+(etaPaired N s).im^2 := by
  unfold etaEnergy
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem etaEnergyLimit_components (s : ℂ) :
    etaEnergyLimit s =
      (etaFactor s*riemannZeta s).re^2+(etaFactor s*riemannZeta s).im^2 := by
  unfold etaEnergyLimit
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem etaEnergyLimit_zero_iff {s : ℂ} (hs : s.re<1) :
    etaEnergyLimit s=0 ↔ riemannZeta s=0 := by
  unfold etaEnergyLimit
  rw [sq_eq_zero_iff,norm_eq_zero,mul_eq_zero,or_iff_right (etaFactor_ne_zero_of_strip hs)]

/-- Exact error propagation through the full quadratic energy (including
the cross terms). No term is dropped, and the finite sum controls its
own energy tolerance. -/
theorem etaEnergy_error_bound {s : ℂ} (hs : 0<s.re) (hs1 : s≠1)
    (N : ℕ) (hN : 1≤N) :
    |etaEnergyLimit s-etaEnergy N s| ≤
      etaTailBudget N s*(2*‖etaPaired N s‖+etaTailBudget N s) := by
  have hd := (abs_norm_sub_norm_le (etaFactor s*riemannZeta s) (etaPaired N s)).trans
    (etaPaired_tail_bound_next hs hs1 N hN)
  change |‖etaFactor s*riemannZeta s‖-‖etaPaired N s‖| ≤ etaTailBudget N s at hd
  have ht : 0≤etaTailBudget N s := (abs_nonneg _).trans hd
  have hsum : ‖etaFactor s*riemannZeta s‖+‖etaPaired N s‖ ≤
      2*‖etaPaired N s‖+etaTailBudget N s := by linarith [(abs_le.mp hd).2]
  unfold etaEnergy etaEnergyLimit
  rw [show ‖etaFactor s*riemannZeta s‖^2-‖etaPaired N s‖^2 =
    (‖etaFactor s*riemannZeta s‖-‖etaPaired N s‖)*
      (‖etaFactor s*riemannZeta s‖+‖etaPaired N s‖) by ring,
    abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul hd hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) ht

theorem zeta_zero_iff_energy_limit_zero {s : ℂ} (hs : 0<s.re) (hs' : s.re<1) :
    riemannZeta s=0 ↔ Tendsto (fun N => etaEnergy N s) atTop (𝓝 0) := by
  have hs1 : s≠1 := by
    intro h
    rw [h,one_re] at hs'
    exact lt_irrefl _ hs'
  constructor
  · intro h
    have hh := etaEnergy_tendsto hs hs1
    rw [(etaEnergyLimit_zero_iff hs').mpr h] at hh
    exact hh
  · intro h
    exact (etaEnergyLimit_zero_iff hs').mp (tendsto_nhds_unique (etaEnergy_tendsto hs hs1) h)

#print axioms etaPaired_tendsto
#print axioms etaEnergy_tendsto
#print axioms etaEnergy_components
#print axioms etaEnergyLimit_components
#print axioms etaEnergyLimit_zero_iff
#print axioms etaEnergy_error_bound
#print axioms zeta_zero_iff_energy_limit_zero
end ATK.BLEulerMaclaurin
