import ATK.IndeterminacyStates

open Filter Topology Set
namespace ATK.IndeterminateProductRepair
open ATK.Indeterminacy ATK.IndeterminacyStates
open Estado7

/-- Exact transport of real germs, not division of formal infinity symbols. -/
theorem product_as_quotient (p q : Ponto) (t : ℝ) :
    p.germe t * q.germe t = p.germe t / q.inv.germe t := by
  rw [Ponto.germe_inv, div_inv_eq_mul]

theorem product_state (p q : Ponto) :
    Comporta (𝓝[>] (0 : ℝ)) (fun t => p.germe t * q.germe t)
      (ponto7 (p.mul q)) := by
  refine comporta_congr ?_ (comporta_germe (p.mul q))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Ponto.germe_mul p q (ne_of_gt ht)

theorem product_zero (p q : Ponto) (h : 0 < p.m + q.m) :
    Tendsto (fun t => p.germe t * q.germe t) (𝓝[>] 0) (𝓝 0) := by
  have hp := product_state p q
  simpa [ponto7, Ponto.mul, h, Comporta] using hp

theorem product_finite (p q : Ponto) (h : p.m + q.m = 0) :
    Tendsto (fun t => p.germe t * q.germe t) (𝓝[>] 0) (𝓝 (p.a * q.a)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← Ponto.germe_mul p q (ne_of_gt ht)]
  simp [Ponto.mul, Ponto.germe, h]

theorem product_plus_inf (p q : Ponto) (h : p.m + q.m < 0) (ha : 0 < p.a * q.a) :
    Tendsto (fun t => p.germe t * q.germe t) (𝓝[>] 0) atTop := by
  have hp := product_state p q
  simpa [ponto7, Ponto.mul, not_lt.mpr h.le, ne_of_lt h, ha, Comporta] using hp

theorem product_minus_inf (p q : Ponto) (h : p.m + q.m < 0) (ha : p.a * q.a < 0) :
    Tendsto (fun t => p.germe t * q.germe t) (𝓝[>] 0) atBot := by
  have hp := product_state p q
  simpa [ponto7, Ponto.mul, not_lt.mpr h.le, ne_of_lt h, not_lt.mpr ha.le, Comporta] using hp

theorem zero_div_positive_inf {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l atTop) :
    Tendsto (fun x => f x / g x) l (𝓝 0) :=
  hf.div_atTop hg

theorem zero_div_negative_inf {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l atBot) :
    Tendsto (fun x => f x / g x) l (𝓝 0) :=
  hf.div_atBot hg

/-- Every nonzero real is a balanced oriented zero-times-infinity limit. -/
theorem zero_times_inf_any_nonzero (L : ℝ) (hL : L ≠ 0) :
    ∃ f g : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      Tendsto g (𝓝[>] 0) atTop ∧
      Tendsto (fun t => f t * g t) (𝓝[>] 0) (𝓝 L) := by
  let p : Ponto := ⟨L, 1, hL⟩
  let q : Ponto := ⟨1, -1, one_ne_zero⟩
  refine ⟨p.germe, q.germe, Ponto.estado_zero_tendsto p (by norm_num [p]),
    Ponto.estado_infinito_tendsto q (by decide) (by norm_num [q]), ?_⟩
  simpa [p, q] using product_finite p q (by norm_num [p, q])

/-- For balanced orders, rewritten L'Hôpital quotient has the exact same coefficient. -/
theorem balanced_derivative_coefficient (p q : Ponto) (hp : p.m ≠ 0)
    (hq : q.inv.m ≠ 0) (h : p.m + q.m = 0) :
    ((derivPonto p hp).div (derivPonto q.inv hq)).a = p.a * q.a := by
  have hm : p.m = q.inv.m := by simp [Ponto.inv]; omega
  change (p.a * (p.m : ℝ)) / (q.a⁻¹ * ((-q.m : ℤ) : ℝ)) = p.a * q.a
  have hcast : (p.m : ℝ) = ((-q.m : ℤ) : ℝ) := by exact_mod_cast hm
  rw [← hcast]
  have hn : (p.m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp
  field_simp [hn, q.a_ne]

/-- Divergence of positive real powers when both base and exponent diverge. -/
theorem inf_pow_inf {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x => f x ^ g x) l atTop := by
  apply tendsto_atTop_mono' l ?_ hf
  filter_upwards [hf.eventually_ge_atTop 1, hg.eventually_ge_atTop 1] with x hfx hgx
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hfx hgx

/-- All five behaviors of zero times positive infinity on the positive punctured germ. -/
theorem zero_mul_inf_five_faces (s : Estado7) (hs : eComportamento s = true) :
    ∃ f g : ℝ → ℝ, Comporta (𝓝[>] (0 : ℝ)) f zero ∧
      Comporta (𝓝[>] (0 : ℝ)) g maisInf ∧
      Comporta (𝓝[>] (0 : ℝ)) (fun t => f t * g t) s := by
  have face : ∀ p q : Ponto, 0 < p.m → q.m < 0 → 0 < q.a →
      ∃ f g : ℝ → ℝ, Comporta (𝓝[>] (0 : ℝ)) f zero ∧
      Comporta (𝓝[>] (0 : ℝ)) g maisInf ∧
      Comporta (𝓝[>] (0 : ℝ)) (fun t => f t * g t) (ponto7 (p.mul q)) :=
    fun p q hp hq ha => ⟨p.germe, q.germe, Ponto.estado_zero_tendsto p hp,
      Ponto.estado_infinito_tendsto q hq ha, product_state p q⟩
  cases s
  · have h := face ⟨1, 2, one_ne_zero⟩ ⟨1, -1, one_ne_zero⟩ (by norm_num) (by norm_num) (by norm_num)
    simpa [ponto7, Ponto.mul] using h
  · have h := face ⟨1, 1, one_ne_zero⟩ ⟨1, -1, one_ne_zero⟩ (by norm_num) (by norm_num) (by norm_num)
    simpa [ponto7, Ponto.mul] using h
  · have h := face ⟨1, 1, one_ne_zero⟩ ⟨1, -2, one_ne_zero⟩ (by norm_num) (by norm_num) (by norm_num)
    simpa [ponto7, Ponto.mul] using h
  · have h := face ⟨-1, 1, by norm_num⟩ ⟨1, -2, one_ne_zero⟩ (by norm_num) (by norm_num) (by norm_num)
    norm_num [ponto7, Ponto.mul] at h ⊢
    exact h
  · refine ⟨fun t => t * sinalAlt t, fun t => t⁻¹, ?_, tendsto_inv_nhdsGT_zero, ?_⟩
    · show Tendsto _ _ _
      refine squeeze_zero_norm (a := fun t => ‖t‖) (fun t => ?_)
        (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)
      simp [sinalAlt, norm_mul, norm_pow]
    · refine comporta_congr ?_ sinalAlt_oscila
      filter_upwards [self_mem_nhdsWithin] with t ht
      field_simp [ne_of_gt (show (0 : ℝ) < t from ht)]
  · simp [eComportamento] at hs
  · simp [eComportamento] at hs

theorem zero_mul_inf_no_universal_state :
    ¬ ∃ s, eComportamento s = true ∧ ∀ f g : ℝ → ℝ,
      Comporta (𝓝[>] (0 : ℝ)) f zero → Comporta (𝓝[>] (0 : ℝ)) g maisInf →
      Comporta (𝓝[>] (0 : ℝ)) (fun t => f t * g t) s := by
  rintro ⟨s, hs, hall⟩
  have key : ∀ r, eComportamento r = true → r ≠ s → False := fun r hr hrs => by
    obtain ⟨f, g, hf, hg, h⟩ := zero_mul_inf_five_faces r hr
    exact hrs (classificacao_exclusiva hr hs h (hall f g hf hg))
  by_cases h : s = zero
  · exact key finito rfl (by rw [h]; decide)
  · exact key zero rfl (Ne.symm h)

end ATK.IndeterminateProductRepair

#print axioms ATK.IndeterminateProductRepair.product_as_quotient
#print axioms ATK.IndeterminateProductRepair.product_state
#print axioms ATK.IndeterminateProductRepair.product_zero
#print axioms ATK.IndeterminateProductRepair.product_finite
#print axioms ATK.IndeterminateProductRepair.product_plus_inf
#print axioms ATK.IndeterminateProductRepair.product_minus_inf
#print axioms ATK.IndeterminateProductRepair.zero_div_positive_inf
#print axioms ATK.IndeterminateProductRepair.zero_div_negative_inf
#print axioms ATK.IndeterminateProductRepair.zero_times_inf_any_nonzero

#print axioms ATK.IndeterminateProductRepair.balanced_derivative_coefficient
#print axioms ATK.IndeterminateProductRepair.inf_pow_inf

#print axioms ATK.IndeterminateProductRepair.zero_mul_inf_five_faces
#print axioms ATK.IndeterminateProductRepair.zero_mul_inf_no_universal_state
