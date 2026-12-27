import ATK.D8ExactReplay
open SimpleGraph ATK.TerceiroTemplo ATK.GapGrafo
namespace ATK.D8ExactReplay

/-- A genuine anchor eliminates the constant mode; use the actual path lemma. -/
theorem anchored_poincare (f : V → ℝ) (h0 : f 0 = 0) :
    (∑ v, (f v)^2) ≤ (65536 : ℝ) * energia w f := by
  have hE : 0 ≤ energia w f := energia_nonneg weight_nonnegative f
  have hv : ∀ v : V, (f v)^2 ≤ (256 : ℝ) * energia w f := by
    intro v
    obtain ⟨p⟩ := connected v 0
    let q := p.toPath
    have hq : (q : cube.Walk v 0).IsPath := q.property
    have hlen : ((q : cube.Walk v 0).length : ℝ) ≤ 256 := by
      have h := hq.length_lt
      rw [cardV] at h
      exact_mod_cast h.le
    have he := somaDarts_le (w := w) (c := 1) weight_nonnegative (by norm_num)
      weight_edge f (q : cube.Walk v 0) hq
    rw [div_one] at he
    calc
      (f v)^2 = (f 0 - f v)^2 := by rw [h0]; ring
      _ ≤ (q : cube.Walk v 0).length * somaDarts f (q : cube.Walk v 0).darts :=
        quadrado_caminho f _
      _ ≤ 256 * energia w f := mul_le_mul hlen he (somaDarts_nonneg f _) (by norm_num)
  calc
    (∑ v, (f v)^2) ≤ ∑ _v : V, (256:ℝ) * energia w f :=
      Finset.sum_le_sum fun v _ => hv v
    _ = _ := by simp [cardV]; ring

/-- Without a certified anchor, equal positive residuals have zero graph energy. -/
theorem anchor_required (c : ℝ) (hc : 0 < c) :
    ¬ ∀ f : V → ℝ, (∀ v, 0 ≤ f v) → c * (∑ v, (f v)^2) ≤ energia w f := by
  intro h
  apply no_unanchored_coercivity c hc
  intro f
  -- The constant example alone suffices.
  have h1 := h (fun _ => 1) (fun _ => by norm_num)
  rw [constant_nonzero_energy, constant_nonzero_norm] at h1
  exfalso
  linarith

#print axioms anchored_poincare
#print axioms anchor_required
end ATK.D8ExactReplay
