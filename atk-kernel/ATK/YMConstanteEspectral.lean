import ATK.WilsonFiniteDecay
import ATK.YMConstanteOtima

/-!
# A constante ótima `K(N,δ)` na cadeia espectral concreta de Wilson (corte finito)

`ATK.YMConstanteOtima.optimalConstant N δ` é a menor constante com `(1+t)^N ≤ K·e^{δt}`.
Aqui ela entra no decaimento do operador de transferência excitado normalizado da rede de
Wilson finita (`ATK.WilsonTransferPositive.excitedNormalized`): todo peso polinomial de grau `N`
é absorvido perdendo `δ = a·m − r` da taxa, com exatamente a constante `K(N, a·m − r)`.

Escopo: corte, volume e acoplamento finitos. Nada aqui é limite do contínuo, reconstrução de
Osterwalder–Schrader nem a lacuna de massa de Clay; não fecha `ymB7` nem `ymO8`.
-/

namespace ATK.YMConstanteEspectral

open Real ATK.YMConstanteOtima

/-- Forma abstrata: qualquer sequência com `0 ≤ uₙ ≤ e^{-a m n}` (por exemplo `‖Sⁿ‖`). -/
theorem polynomial_weight_absorb (u : ℕ → ℝ) {a m r : ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (hdec : ∀ n : ℕ, u n ≤ exp (-a * m * n)) (hr : r < a * m) (N n : ℕ) :
    (1 + (n : ℝ)) ^ N * u n ≤ optimalConstant N (a * m - r) * exp (-(r * n)) := by
  have hδ : 0 < a * m - r := sub_pos.mpr hr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := optimal_absorb N hδ hn
  have hpos : 0 ≤ optimalConstant N (a * m - r) * exp ((a * m - r) * n) :=
    (pow_nonneg (by linarith) N).trans h1
  calc (1 + (n : ℝ)) ^ N * u n
      ≤ (optimalConstant N (a * m - r) * exp ((a * m - r) * n)) * u n :=
        mul_le_mul_of_nonneg_right h1 (hu0 n)
    _ ≤ (optimalConstant N (a * m - r) * exp ((a * m - r) * n)) * exp (-a * m * n) :=
        mul_le_mul_of_nonneg_left (hdec n) hpos
    _ = optimalConstant N (a * m - r) * exp (-(r * n)) := by
        rw [mul_assoc, ← exp_add]; congr 2; ring

/-- A constante `K(N, a m − r)` não pode ser trocada por nenhuma menor que valha para o
envelope escalar `e^{-a m t}` em todo `t ≥ 0` (minimalidade de `YMConstanteOtima`). -/
theorem envelope_constant_least {a m r C : ℝ} (hr : r < a * m) (N : ℕ)
    (hC : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ N * exp (-(a * m) * t) ≤ C * exp (-(r * t))) :
    optimalConstant N (a * m - r) ≤ C := by
  apply optimal_minimal N (sub_pos.mpr hr)
  intro t ht
  calc (1 + t) ^ N = (1 + t) ^ N * exp (-(a * m) * t) * exp ((a * m) * t) := by
        rw [mul_assoc, ← exp_add]; simp
    _ ≤ C * exp (-(r * t)) * exp ((a * m) * t) :=
        mul_le_mul_of_nonneg_right (hC t ht) (exp_pos _).le
    _ = C * exp ((a * m - r) * t) := by
        rw [mul_assoc, ← exp_add]; congr 2; ring

end ATK.YMConstanteEspectral

namespace ATK.YMConstanteEspectral
open Real ATK.YMConstanteOtima ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance espectralMS : MeasurableSpace (SU N) := borel _
local instance espectralMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance

/-- Rede de Wilson finita, acoplamento `β ≥ 0`, espaçamento `a > 0`: existe taxa `m > 0` tal
que, para todo grau `k` e todo `r < a m`, o peso `(1+n)^k` sobre o operador de transferência
excitado normalizado custa exatamente a constante ótima `K(k, a m − r)`. -/
theorem wilson_polynomial_decay {β a : ℝ} (hb : 0 ≤ β) (ha : 0 < a) :
    ∃ m : ℝ, 0 < m ∧ ∀ (k : ℕ) (r : ℝ), r < a * m → ∀ n : ℕ,
      (1 + (n : ℝ)) ^ k * ‖(excitedNormalized (d := d) (L := L) (N := N) β) ^ n‖ ≤
        optimalConstant k (a * m - r) * exp (-(r * n)) := by
  obtain ⟨m, hm, h⟩ := finite_wilson_decay (d := d) (L := L) (N := N) hb ha
  exact ⟨m, hm, fun k r hr n =>
    polynomial_weight_absorb (fun n => ‖(excitedNormalized (d := d) (L := L) (N := N) β) ^ n‖)
      (fun _ => ContinuousLinearMap.opNorm_nonneg _) h hr k n⟩

end ATK.YMConstanteEspectral

#print axioms ATK.YMConstanteEspectral.polynomial_weight_absorb
#print axioms ATK.YMConstanteEspectral.envelope_constant_least
#print axioms ATK.YMConstanteEspectral.wilson_polynomial_decay
