import ATK.ZeroCertificado
import ATK.RHTerminal

/-! Exact primitive lemmas extracted from DeltaCertificado; no finite disk computation imported here. -/

open Complex Metric Set
namespace ATK.DeltaCert
open ATK.Cert ATK.EMGeral ATK.ZeroCert ATK.ClosedMath.Terminal

/-! ## 1. Potências reais por certificado de raiz -/

/-- `0 ≤ lo`, `lo^q m^p ≤ 1 ≤ hi^q m^p`, `0 ≤ hi`. -/
def rootOk (q p m : ℕ) (lo hi : ℚ) : Bool :=
  decide (0 ≤ lo ∧ lo ^ q * (m : ℚ) ^ p ≤ 1 ∧ 1 ≤ hi ^ q * (m : ℚ) ^ p ∧ 0 ≤ hi)

theorem mem_root {q p m : ℕ} {lo hi : ℚ} (hq : 0 < q) (hm : 1 ≤ m)
    (h : rootOk q p m lo hi = true) : IR.mem ((m : ℝ) ^ (-((p : ℝ) / q))) ⟨lo, hi⟩ := by
  simp only [rootOk, decide_eq_true_eq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set y := (m : ℝ) ^ (-((p : ℝ) / q)) with hy
  have hypos : 0 < y := Real.rpow_pos_of_pos hm0 _
  have hq0 : q ≠ 0 := by omega
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hmp : (0 : ℝ) < (m : ℝ) ^ p := by positivity
  have hyq : y ^ q * (m : ℝ) ^ p = 1 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    have e : -((p : ℝ) / q) * (q : ℝ) = -(p : ℝ) := by field_simp
    rw [e, Real.rpow_neg hm0.le, Real.rpow_natCast, inv_mul_cancel₀ hmp.ne']
  have h1' : ((lo : ℝ)) ^ q * (m : ℝ) ^ p ≤ 1 := by exact_mod_cast h1
  have h2' : 1 ≤ ((hi : ℝ)) ^ q * (m : ℝ) ^ p := by exact_mod_cast h2
  have h0' : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have h3' : (0 : ℝ) ≤ hi := by exact_mod_cast h3
  constructor
  · have : ((lo : ℝ)) ^ q ≤ y ^ q := le_of_mul_le_mul_right (h1'.trans hyq.symm.le) hmp
    exact (pow_le_pow_iff_left₀ h0' hypos.le hq0).mp this
  · have : y ^ q ≤ ((hi : ℝ)) ^ q := le_of_mul_le_mul_right (hyq.le.trans h2') hmp
    exact (pow_le_pow_iff_left₀ hypos.le h3' hq0).mp this

/-- `m^{−(σ + it)} = m^{−σ} e^{i(−t log m)}`. -/
theorem cpow_gen {m : ℕ} (hm : 1 ≤ m) (σ t : ℝ) :
    (m : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      (((m : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (I * ((-t * Real.log m : ℝ) : ℂ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hlog : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hm0.le, Complex.ofReal_natCast]
  rw [Complex.cpow_def_of_ne_zero hmC, hlog, Real.rpow_def_of_pos hm0, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

end ATK.DeltaCert

#print axioms ATK.DeltaCert.mem_root
#print axioms ATK.DeltaCert.cpow_gen
