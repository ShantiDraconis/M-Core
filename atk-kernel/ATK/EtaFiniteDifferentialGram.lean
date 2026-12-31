import ATK.EtaUniformParameterBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace ATK.BLEulerMaclaurin
open Complex

noncomputable def etaMode (n : ℕ) (s : ℂ) : ℂ :=
  (((2*n+1:ℕ):ℂ)^(-s) - ((2*n+2:ℕ):ℂ)^(-s))

noncomputable def etaModeDerivative (n : ℕ) (s : ℂ) : ℂ :=
  (((2*n+2:ℕ):ℂ)^(-s) * Complex.log ((2*n+2:ℕ):ℂ)
    - ((2*n+1:ℕ):ℂ)^(-s) * Complex.log ((2*n+1:ℕ):ℂ))

theorem etaMode_hasDerivAt (n : ℕ) (s : ℂ) :
    HasDerivAt (etaMode n) (etaModeDerivative n s) s := by
  have h1 : ((2*n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
  have h2 : ((2*n+2:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show 2*n+2 ≠ 0 by omega)
  have hneg : HasDerivAt (fun x : ℂ => -x) (-1) s := (hasDerivAt_id s).neg
  have hA := hneg.const_cpow (c:=((2*n+1:ℕ):ℂ)) (Or.inl h1)
  have hB := hneg.const_cpow (c:=((2*n+2:ℕ):ℂ)) (Or.inl h2)
  convert hA.sub hB using 1
  · rfl
  · unfold etaModeDerivative
    ring

theorem etaPaired_hasDerivAt (N : ℕ) (s : ℂ) :
    HasDerivAt (etaPaired N) (∑ n ∈ Finset.range N, etaModeDerivative n s) s := by
  exact HasDerivAt.fun_sum (fun n _ => etaMode_hasDerivAt n s)

theorem etaPaired_deriv_exact (N : ℕ) (s : ℂ) :
    deriv (etaPaired N) s = ∑ n ∈ Finset.range N, etaModeDerivative n s :=
  (etaPaired_hasDerivAt N s).deriv

/-- All finite cross terms preserved in the real Gram matrix. In particular no
isolated diagonal term is treated as the full norm square. -/
noncomputable def etaGram (s : ℂ) (n m : ℕ) : ℝ :=
  (etaMode n s).re * (etaMode m s).re + (etaMode n s).im * (etaMode m s).im

theorem etaGram_symm (s : ℂ) (n m : ℕ) :
    etaGram s n m = etaGram s m n := by unfold etaGram; ring

theorem etaEnergy_gram_exact (N : ℕ) (s : ℂ) :
    etaEnergy N s = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, etaGram s n m := by
  rw [etaEnergy_components]
  have hRe : (etaPaired N s).re = ∑ n ∈ Finset.range N, (etaMode n s).re := by
    change Complex.reCLM (∑ n ∈ Finset.range N, etaMode n s) = _
    rw [map_sum]
    rfl
  have hIm : (etaPaired N s).im = ∑ n ∈ Finset.range N, (etaMode n s).im := by
    change Complex.imCLM (∑ n ∈ Finset.range N, etaMode n s) = _
    rw [map_sum]
    rfl
  rw [hRe,hIm,pow_two,pow_two,Finset.sum_mul_sum,Finset.sum_mul_sum]
  simp only [etaGram,Finset.sum_add_distrib]

#print axioms etaMode_hasDerivAt
#print axioms etaPaired_hasDerivAt
#print axioms etaPaired_deriv_exact
#print axioms etaGram_symm
#print axioms etaEnergy_gram_exact
end ATK.BLEulerMaclaurin
