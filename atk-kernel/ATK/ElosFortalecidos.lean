import ATK.ObligationChains
import ATK.RelacionalDN
import ATK.NSExplosao

/-!
# Elos RH.1, RH.2, RH.4, NS.1: variantes fortalecidas (22/12/2026)

Para cada elo aberto, a variante fortalecida concreta que se testou, e o resultado no kernel.

* **RH.2 sem gênero** (refutada aqui): "função inteira sem zeros fora da reta real, com
  coeficientes de Taylor `≥ 0`, tem sequência de coeficientes TN". Falsa: `e^{w²}` não tem zero
  nenhum, tem coeficientes `≥ 0` e o menor `2×2` das linhas `1,2` e colunas `0,1` vale `-1`. A ponte
  RH.2 precisa da hipótese de gênero (Hadamard/Edrei), não só da localização dos zeros; com ela
  está provado (`ATK.XiCresc.tn_de_rh`, descarregado em `ATK.MapaLacunas.rh_edrei`).
* **RH.4 finito** (refutada, a partir de `ATK.RelacionalDN.DN_pos`): "`D_N = 0` para algum `N`".
  Falsa incondicionalmente; RH.4 só pode valer no limite.
* **NS.1 ⇒ dados grandes** (refutada antes, `ATK.NSExplosao.explosao_comparacao`): a desigualdade
  de comparação sozinha admite explosão em tempo finito.
* **RH.1**: nenhuma variante fortalecida concreta nova foi encontrada (a positividade total estrita
  falha trivialmente pelas entradas acima da diagonal, `toep_nao_estrita`, e não informa nada).
-/

open ATK.ToeplitzTN (toep)

namespace ATK.ElosFortalecidos

/-! ## RH.2 sem gênero -/

/-- Coeficientes de `e^{w²}`: `c_{2k} = 1/k!`, `c_{ímpar} = 0`. -/
noncomputable def cExpQuad (n : ℕ) : ℝ := if Even n then ((n / 2).factorial : ℝ)⁻¹ else 0

theorem cExpQuad_nonneg (n : ℕ) : 0 ≤ cExpQuad n := by
  unfold cExpQuad; split_ifs <;> positivity

theorem hasSum_cExpQuad (w : ℂ) :
    HasSum (fun n => (cExpQuad n : ℂ) * w ^ n) (Complex.exp (w ^ 2)) := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  have hzero : ∀ n ∉ Set.range (fun k : ℕ => 2 * k), (cExpQuad n : ℂ) * w ^ n = 0 := by
    intro n hn
    have : ¬ Even n := fun ⟨k, hk⟩ => hn ⟨k, show 2 * k = n by omega⟩
    simp [cExpQuad, this]
  rw [← hinj.hasSum_iff hzero]
  have h := NormedSpace.expSeries_div_hasSum_exp (w ^ 2)
  rw [← Complex.exp_eq_exp_ℂ] at h
  convert h using 1
  funext k
  simp [cExpQuad, pow_mul, div_eq_mul_inv, mul_comm]
  left; ring

theorem expQuad_sem_zeros (w : ℂ) : Complex.exp (w ^ 2) ≠ 0 := Complex.exp_ne_zero _

theorem expQuad_nao_tn : ¬ (toep cExpQuad).IsTotallyNonneg := by
  intro h
  have hI : StrictMono (![1, 2] : Fin 2 → ℕ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hJ : StrictMono (![0, 1] : Fin 2 → ℕ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have := h hI hJ
  rw [Matrix.det_fin_two] at this
  norm_num [toep, cExpQuad, Matrix.submatrix] at this

/-- **Variante fortalecida de RH.2 refutada**: zeros (vacuamente) reais e coeficientes `≥ 0` não
dão TN. -/
theorem rh2_sem_genero_refutado :
    ∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧
      (∀ w : ℂ, HasSum (fun n => (c n : ℂ) * w ^ n) (Complex.exp (w ^ 2))) ∧
      (∀ w : ℂ, Complex.exp (w ^ 2) ≠ 0) ∧ ¬ (toep c).IsTotallyNonneg :=
  ⟨cExpQuad, cExpQuad_nonneg, hasSum_cExpQuad, expQuad_sem_zeros, expQuad_nao_tn⟩

/-! ## RH.4 finito -/

/-- **Variante fortalecida de RH.4 refutada**: nenhum `D_N` se anula. -/
theorem rh4_finito_refutado : ¬ ∃ N, ATK.Conditional.Riemann.DN N = 0 := by
  rintro ⟨N, hN⟩
  exact (ATK.RelacionalDN.DN_pos N).ne' hN

/-! ## RH.1: a positividade estrita é vazia -/

/-- A Toeplitz triangular nunca é estritamente positiva: a entrada `(0,1)` é `0`. -/
theorem toep_nao_estrita (a : ℕ → ℝ) : ¬ ∀ i j, 0 < toep a i j := by
  intro h
  have := h 0 1
  simp [toep] at this

end ATK.ElosFortalecidos

#print axioms ATK.ElosFortalecidos.hasSum_cExpQuad
#print axioms ATK.ElosFortalecidos.expQuad_nao_tn
#print axioms ATK.ElosFortalecidos.rh2_sem_genero_refutado
#print axioms ATK.ElosFortalecidos.rh4_finito_refutado
#print axioms ATK.ElosFortalecidos.toep_nao_estrita
