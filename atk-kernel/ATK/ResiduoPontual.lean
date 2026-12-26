import Mathlib.Algebra.Order.Floor.Semifield
import ATK.ResiduoMoebius
import ATK.Conditional.Riemann

/-!
# O resíduo corrigido, ponto a ponto, no `residualSq` do kernel

Coeficientes `cB k = −μ(k+1) + N·A_N·𝟙_{k+1=N}` na convenção `r = χ − Σ c_k ρ_{k+1}` de
`ATK.Conditional.Riemann.residualSq`.

* `soma_cB_div`: `Σ cB_k/(k+1) = 0`.
* `residuo_maior_que_um`: para `t > 1`, `r(t) = 0`.
* `residuo_no_intervalo`: para `1/(m+1) < t ≤ 1/m` (`m ≥ 1`), `r(t) = B_N(m)`.

Daqui, `residualSq N cB = Σ_{m≥1} B_N(m)²·(1/m − 1/(m+1)) = W_N` é a soma de integrais de funções
constantes em `(1/(m+1), 1/m]`; esse passo de teoria da medida segue registrado como lacuna.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ATK.ResiduoPontual

open ATK.ResiduoMoebius ATK.Conditional.Riemann

/-- Coeficientes do resíduo corrigido na convenção do kernel. -/
noncomputable def cB (N : ℕ) (k : Fin N) : ℝ :=
  -(μ (k.val + 1) : ℝ) + if k.val + 1 = N then N * A N else 0

theorem fin_sum_eq_Ioc (N : ℕ) (f : ℕ → ℝ) :
    ∑ k : Fin N, f (k.val + 1) = ∑ k ∈ Ioc 0 N, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1))]
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le n)]

/-- `Σ_k cB_k · g(k+1) = −Σ_{k≤N} μ(k) g(k) + N·A_N·g(N)`. -/
theorem soma_cB (N : ℕ) (hN : 1 ≤ N) (g : ℕ → ℝ) :
    ∑ k : Fin N, cB N k * g (k.val + 1) =
      -∑ k ∈ Ioc 0 N, (μ k : ℝ) * g k + N * A N * g N := by
  calc ∑ k : Fin N, cB N k * g (k.val + 1)
      = ∑ k : Fin N, (fun j : ℕ => -((μ j : ℝ) * g j) + if j = N then N * A N * g j else 0)
          (k.val + 1) := by
        refine Fintype.sum_congr _ _ fun k => ?_
        simp only [cB]; split_ifs <;> ring
    _ = ∑ k ∈ Ioc 0 N, (-((μ k : ℝ) * g k) + if k = N then N * A N * g k else 0) :=
        fin_sum_eq_Ioc N (fun j : ℕ => -((μ j : ℝ) * g j) + if j = N then N * A N * g j else 0)
    _ = _ := by
        rw [sum_add_distrib, sum_neg_distrib, sum_ite_eq', if_pos (by simp; omega)]

theorem soma_cB_div (N : ℕ) (hN : 1 ≤ N) : ∑ k : Fin N, cB N k * (1 / ((k.val + 1 : ℕ) : ℝ)) = 0 := by
  rw [soma_cB N hN (fun j => 1 / (j : ℝ))]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hA : ∑ k ∈ Ioc 0 N, (μ k : ℝ) * (1 / (k : ℝ)) = A N := by simp only [A, mul_one_div]
  rw [hA, mul_one_div, mul_div_cancel_left₀ (A N) hN']
  ring

/-- Para `t > 1` o resíduo é nulo. -/
theorem residuo_maior_que_um (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 1 < t) :
    chi t - ∑ k : Fin N, cB N k * rho (k.val + 1) t = 0 := by
  have hchi : chi t = 0 := by
    simp [chi, Set.indicator, Set.mem_Ioc, not_le.mpr ht]
  have hrho : ∀ k : Fin N, rho (k.val + 1) t = 1 / ((k.val + 1 : ℕ) : ℝ) * (1 / t) := by
    intro k
    have hk : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.val + 1)
    have hpos : 0 < ((k.val + 1 : ℕ) : ℝ) * t := by positivity
    have hlt : 1 / (((k.val + 1 : ℕ) : ℝ) * t) < 1 := by
      rw [div_lt_one hpos]; nlinarith
    simp only [rho]
    rw [Int.fract_eq_self.mpr ⟨by positivity, by simpa using hlt⟩]
    field_simp
  simp_rw [hrho, ← mul_assoc, ← sum_mul, soma_cB_div N hN, zero_mul, hchi, sub_zero]

/-- **No intervalo `(1/(m+1), 1/m]`, `r(t) = B_N(m)`.** -/
theorem residuo_no_intervalo (N : ℕ) (hN : 1 ≤ N) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (h1 : 1 / ((m : ℝ) + 1) < t) (h2 : t ≤ 1 / m) :
    chi t - ∑ k : Fin N, cB N k * rho (k.val + 1) t = B N m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 < t := lt_trans (by positivity) h1
  set y : ℝ := 1 / t with hy
  have hy0 : 0 ≤ y := by positivity
  have hym : (m : ℝ) ≤ y := by
    rw [hy, le_div_iff₀ ht0]; rw [le_div_iff₀ hm0] at h2; linarith
  have hym1 : y < (m : ℝ) + 1 := by
    rw [hy, div_lt_iff₀ ht0]; rw [div_lt_iff₀ (by positivity)] at h1; linarith
  have hfl : ⌊y⌋₊ = m := by
    rw [Nat.floor_eq_iff hy0]; exact ⟨hym, hym1⟩
  have hchi : chi t = 1 := by
    have : t ≤ 1 := h2.trans (by rw [div_le_one hm0]; exact_mod_cast hm)
    simp [chi, Set.indicator, Set.mem_Ioc, ht0, this]
  have hrho : ∀ j : ℕ, 1 ≤ j → rho j t = y / j - ((m / j : ℕ) : ℝ) := by
    intro j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hq : 1 / ((j : ℝ) * t) = y / j := by rw [hy]; field_simp
    simp only [rho, hq]
    have hnn : 0 ≤ y / j := by positivity
    rw [Int.fract, ← Int.natCast_floor_eq_floor hnn, Nat.floor_div_natCast, hfl, Int.cast_natCast]
  have hsum : ∑ k : Fin N, cB N k * rho (k.val + 1) t =
      ∑ k : Fin N, cB N k * (y * (1 / ((k.val + 1 : ℕ) : ℝ)) - (((m / (k.val + 1) : ℕ)) : ℝ)) := by
    refine Fintype.sum_congr _ _ fun k => ?_
    rw [hrho (k.val + 1) (by omega)]; ring
  rw [hchi, hsum]
  simp_rw [mul_sub, sum_sub_distrib]
  have e1 : ∑ k : Fin N, cB N k * (y * (1 / ((k.val + 1 : ℕ) : ℝ))) = 0 := by
    have : ∀ k : Fin N, cB N k * (y * (1 / ((k.val + 1 : ℕ) : ℝ))) =
        y * (cB N k * (1 / ((k.val + 1 : ℕ) : ℝ))) := fun k => by ring
    rw [Fintype.sum_congr _ _ this, ← mul_sum, soma_cB_div N hN, mul_zero]
  rw [e1, soma_cB N hN (fun j => ((m / j : ℕ) : ℝ))]
  simp only [B]; ring

end ATK.ResiduoPontual

#print axioms ATK.ResiduoPontual.soma_cB_div
#print axioms ATK.ResiduoPontual.residuo_maior_que_um
#print axioms ATK.ResiduoPontual.residuo_no_intervalo

/-! ## Integral → série -/

namespace ATK.ResiduoPontual

open ATK.ResiduoMoebius ATK.Conditional.Riemann MeasureTheory Set

/-- O resíduo corrigido como função de `t`. -/
noncomputable def r (N : ℕ) (t : ℝ) : ℝ := chi t - ∑ k : Fin N, cB N k * rho (k.val + 1) t

/-- Intervalos `(1/(m+2), 1/(m+1)]`. -/
def I (m : ℕ) : Set ℝ := Set.Ioc (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1))

theorem I_disjoint : Pairwise (Function.onFun Disjoint I) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (I i) (I j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro t ⟨hi1, _⟩ ⟨_, hj2⟩
    have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      linarith
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem iUnion_I : (⋃ m, I m) = Set.Ioc (0 : ℝ) 1 := by
  ext t
  simp only [mem_iUnion, I, Set.mem_Ioc]
  constructor
  · rintro ⟨m, h1, h2⟩
    exact ⟨lt_trans (by positivity) h1, h2.trans (by
      rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith)⟩
  · rintro ⟨h0, h1⟩
    set y := 1 / t
    have hy1 : 1 ≤ y := by rw [le_div_iff₀ h0]; linarith
    refine ⟨⌊y⌋₊ - 1, ?_, ?_⟩
    · have hfl : (⌊y⌋₊ : ℝ) - 1 + 2 = ⌊y⌋₊ + 1 := by ring
      have hc : ((⌊y⌋₊ - 1 : ℕ) : ℝ) = (⌊y⌋₊ : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_floor_iff y |>.mpr hy1)]; simp
      rw [hc, hfl, div_lt_iff₀ (by positivity)]
      have := Nat.lt_floor_add_one y
      have : y * t = 1 := by simp [y, h0.ne']
      nlinarith
    · have hc : ((⌊y⌋₊ - 1 : ℕ) : ℝ) + 1 = ⌊y⌋₊ := by
        rw [Nat.cast_sub (Nat.one_le_floor_iff y |>.mpr hy1)]; simp
      have hpos : (0 : ℝ) < ⌊y⌋₊ := by
        have := (Nat.one_le_floor_iff y).mpr hy1
        exact_mod_cast this
      rw [hc, le_div_iff₀ hpos]
      have := Nat.floor_le (by linarith : (0 : ℝ) ≤ y)
      have : y * t = 1 := by simp [y, h0.ne']
      nlinarith

theorem r_em_I (N : ℕ) (hN : 1 ≤ N) (m : ℕ) {t : ℝ} (ht : t ∈ I m) : r N t = B N (m + 1) := by
  obtain ⟨h1, h2⟩ := ht
  exact residuo_no_intervalo N hN (m := m + 1) (by omega) (by push_cast; convert h1 using 2; ring)
    (by push_cast; exact h2)

theorem B_cota (N : ℕ) (hN : 1 ≤ N) (m : ℕ) : |B N m| ≤ 1 + N + N * |A N| := by
  rw [B_frac hN]
  have h1 : |∑ k ∈ Finset.Ioc 0 N, (μ k : ℝ) * (((m % k : ℕ) : ℝ) / k)| ≤ N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.Ioc 0 N, |(μ k : ℝ) * (((m % k : ℕ) : ℝ) / k)|
        ≤ ∑ k ∈ Finset.Ioc 0 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk0 : 0 < k := (Finset.mem_Ioc.mp hk).1
          rw [abs_mul]
          have hmu : |(μ k : ℝ)| ≤ 1 := by
            have := ArithmeticFunction.abs_moebius_le_one (n := k)
            exact_mod_cast this
          have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
          have hfr : |((m % k : ℕ) : ℝ) / k| ≤ 1 := by
            rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hk'.le), div_le_one hk']
            exact_mod_cast (Nat.mod_lt m hk0).le
          nlinarith [abs_nonneg ((μ k : ℝ)), abs_nonneg (((m % k : ℕ) : ℝ) / k)]
      _ = N := by simp
  have h2 : |(N : ℝ) * A N * (((m % N : ℕ) : ℝ) / N)| ≤ N * |A N| := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have he : (N : ℝ) * A N * (((m % N : ℕ) : ℝ) / N) = A N * ((m % N : ℕ) : ℝ) := by
      field_simp
    have hx : ((m % N : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.mod_lt m (by omega)).le
    rw [he, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((m % N : ℕ) : ℝ) from Nat.cast_nonneg _)]
    have := abs_nonneg (A N)
    nlinarith
  calc |1 + ∑ k ∈ Finset.Ioc 0 N, (μ k : ℝ) * (((m % k : ℕ) : ℝ) / k) -
        N * A N * (((m % N : ℕ) : ℝ) / N)|
      ≤ |1 + ∑ k ∈ Finset.Ioc 0 N, (μ k : ℝ) * (((m % k : ℕ) : ℝ) / k)| +
        |N * A N * (((m % N : ℕ) : ℝ) / N)| := abs_sub _ _
    _ ≤ (1 + N) + N * |A N| := by
        gcongr
        exact (abs_add_le _ _).trans (by simpa using add_le_add_left h1 1)
    _ = 1 + N + N * |A N| := by ring

theorem r_measurable (N : ℕ) : Measurable (r N) := by
  unfold r chi rho
  refine Measurable.sub ?_ ?_
  · exact measurable_const.indicator measurableSet_Ioc
  · refine Finset.measurable_sum _ fun k _ => ?_
    exact measurable_const.mul (measurable_fract.comp
      (measurable_const.div (measurable_const.mul measurable_id)))

theorem integrableOn_r_sq (N : ℕ) (hN : 1 ≤ N) :
    IntegrableOn (fun t => r N t ^ 2) (Set.Ioc 0 1) := by
  have hK : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖r N t ^ 2‖ ≤ (1 + N + N * |A N|) ^ 2 := by
    intro t ht
    rw [← iUnion_I, mem_iUnion] at ht
    obtain ⟨m, hm⟩ := ht
    rw [r_em_I N hN m hm, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (B_cota N hN _) 2
  refine Measure.integrableOn_of_bounded (M := (1 + N + N * |A N|) ^ 2) ?_
    ((r_measurable N).pow_const 2).aestronglyMeasurable ?_
  · simp [Real.volume_Ioc]
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hK)

/-- **Integral → série**: `residualSq N cB = Σ_{m≥1} B_N(m)²·(1/m − 1/(m+1))`. -/
theorem residualSq_serie (N : ℕ) (hN : 1 ≤ N) :
    residualSq N (cB N) =
      ∑' m : ℕ, B N (m + 1) ^ 2 * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have h1 : ∫ t in Set.Ioi (1 : ℝ), r N t ^ 2 = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun t ht => by
      simp only [r, residuo_maior_que_um N hN ht]; ring)]
    simp
  have hint1 : IntegrableOn (fun t => r N t ^ 2) (Set.Ioi 1) :=
    (integrableOn_zero).congr_fun (fun t ht => by
      simp only [r, residuo_maior_que_um N hN ht]; ring) measurableSet_Ioi
  show ∫ t in Set.Ioi (0 : ℝ), r N t ^ 2 = _
  rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (integrableOn_r_sq N hN) hint1, h1, add_zero, ← iUnion_I,
    integral_iUnion (s := I) (fun m => measurableSet_Ioc) I_disjoint (by rw [iUnion_I]; exact integrableOn_r_sq N hN)]
  refine tsum_congr fun m => ?_
  rw [setIntegral_congr_fun (s := I m) measurableSet_Ioc (g := fun _ => B N (m + 1) ^ 2)
    (fun t ht => by simp only [r_em_I N hN m ht]), setIntegral_const, smul_eq_mul]
  rw [I, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal]
  · ring
  · have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

/-- **`D_N ≤` série do resíduo corrigido.** -/
theorem DN_le_serie (N : ℕ) (hN : 1 ≤ N) :
    DN N ≤ ∑' m : ℕ, B N (m + 1) ^ 2 * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := by
  rw [← residualSq_serie N hN]
  exact ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact integral_nonneg fun _ => sq_nonneg _⟩ (cB N)

end ATK.ResiduoPontual

#print axioms ATK.ResiduoPontual.residualSq_serie
#print axioms ATK.ResiduoPontual.DN_le_serie
