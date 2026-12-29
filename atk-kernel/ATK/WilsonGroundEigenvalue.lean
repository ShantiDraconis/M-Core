import ATK.WilsonTransferStrictPositive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

namespace ATK.WilsonTransferPositive
open scoped ENNReal ComplexConjugate
open Module End
set_option maxHeartbeats 1200000

theorem positive_compact_top_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hc : IsCompactOperator T)
    (hs : T.toLinearMap.IsSymmetric) (hp : ∀ v, 0 ≤ (inner ℂ v (T v)).re)
    (hne : T ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ T v = (‖T‖ : ℂ) • v := by
  haveI : Nontrivial E := by
    rcases subsingleton_or_nontrivial E with h|h
    · exact False.elim (hne (by ext v; exact Subsingleton.elim _ _))
    · exact h
  obtain ⟨lam,hlam,hn⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty (spectrum.nonempty T)
  rw [T.spectralRadius_eq_nnnorm hs.isSelfAdjoint] at hn
  have hn' : ‖lam‖ = ‖T‖ := by
    simpa using congrArg ENNReal.toReal hn
  have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hne
  have hlamne : lam ≠ 0 := norm_ne_zero_iff.mp (hn' ▸ hpos.ne')
  have hev := (hc.hasEigenvalue_iff_mem_spectrum hlamne).mpr hlam
  obtain ⟨v,hv,hvne⟩ := hev.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv
  have hi : conj lam = lam := hs.conj_eigenvalue_eq_self hev
  have him : lam.im = 0 := by
    have h := congrArg Complex.im hi
    simp only [Complex.conj_im] at h
    linarith
  have hre : (lam.re : ℂ) = lam := Complex.ext (by simp) (by simp [him])
  have hrEV : HasEigenvalue T.toLinearMap (lam.re : ℂ) := by rw [hre]; exact hev
  have hlamp : 0 ≤ lam.re := eigenvalue_nonneg_of_nonneg hrEV (fun x => hp x)
  have hreal : ‖lam‖ = lam.re := by
    conv_lhs => rw [← hre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlamp]
  have hlameq : lam = (‖T‖ : ℂ) := by
    rw [← hre, ← hreal, hn']
  exact ⟨v,hvne, hlameq ▸ hv⟩

#print axioms positive_compact_top_eigenvector
end ATK.WilsonTransferPositive
