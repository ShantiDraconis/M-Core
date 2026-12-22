import ATK.GramExato

/-!
# ATK — Correlação normalizada da Gram de Báez-Duarte: invariância por escala e redução a coprimos

`ATK.GramExato.escala` (auditado no congelamento) dá `G_{ah,ak} = G_{hk}/a` para
`G_{jk} = ∫₀^∞ ρ_j ρ_k`, `ρ_k(t) = {1/(kt)}`. Daqui, sem nenhuma hipótese sobre RH:

* `C_escala`: a correlação `C_{jk} = G_{jk}/√(G_{jj} G_{kk})` satisfaz `C_{aj,ak} = C_{jk}`;
* `C_mdc`: `C_{jk} = C_{j/d,k/d}` com `d = mdc(j,k)`, e o par reduzido é coprimo (`coprimos_reduzidos`);
* `G_mdc`: `G_{jk} = G_{j/d,k/d}/d` (a mesma forma de `ATK.GramMdc.gram_scaling_gcd`).

A matriz de correlação infinita é, portanto, uma função dos pares coprimos `(h, k)`; os valores exatos
nesses pares são os de Vasyunin (conferidos numericamente em `pesquisa/rodada2/RH_Gram.md`, §1).
-/

open MeasureTheory Set

namespace ATK.GramCorrelacao

open ATK.Conditional.Riemann (rho)

/-- `G_{jk} = ∫₀^∞ ρ_j ρ_k`. -/
noncomputable def G (j k : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), rho j t * rho k t

/-- Correlação normalizada. -/
noncomputable def C (j k : ℕ) : ℝ := G j k / Real.sqrt (G j j * G k k)

/-- `G_{aj,ak} = G_{jk}/a` (é `ATK.GramExato.escala`). -/
theorem G_escala (a j k : ℕ) (ha : 1 ≤ a) : G (a * j) (a * k) = (a : ℝ)⁻¹ * G j k :=
  ATK.GramExato.escala a j k ha

/-- **Invariância da correlação por escala**: `C_{aj,ak} = C_{jk}`. -/
theorem C_escala (a j k : ℕ) (ha : 1 ≤ a) : C (a * j) (a * k) = C j k := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  unfold C
  rw [G_escala a j k ha, G_escala a j j ha, G_escala a k k ha]
  have e : (a : ℝ)⁻¹ * G j j * ((a : ℝ)⁻¹ * G k k) = (a : ℝ)⁻¹ ^ 2 * (G j j * G k k) := by ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    mul_div_mul_left _ _ (inv_ne_zero ha'.ne')]

/-- O par reduzido por `mdc` é coprimo. -/
theorem coprimos_reduzidos (j k : ℕ) (hj : 0 < j) :
    Nat.Coprime (j / Nat.gcd j k) (k / Nat.gcd j k) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left k hj)

/-- `G_{jk} = G_{j/d,k/d}/d`, `d = mdc(j,k)`. -/
theorem G_mdc (j k : ℕ) (hj : 0 < j) :
    G j k = (Nat.gcd j k : ℝ)⁻¹ * G (j / Nat.gcd j k) (k / Nat.gcd j k) := by
  have hd : 1 ≤ Nat.gcd j k := Nat.gcd_pos_of_pos_left k hj
  have h := G_escala (Nat.gcd j k) (j / Nat.gcd j k) (k / Nat.gcd j k) hd
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left j k), Nat.mul_div_cancel' (Nat.gcd_dvd_right j k)] at h

/-- **A correlação só depende do par coprimo**: `C_{jk} = C_{j/d,k/d}`. -/
theorem C_mdc (j k : ℕ) (hj : 0 < j) :
    C j k = C (j / Nat.gcd j k) (k / Nat.gcd j k) := by
  have hd : 1 ≤ Nat.gcd j k := Nat.gcd_pos_of_pos_left k hj
  have h := C_escala (Nat.gcd j k) (j / Nat.gcd j k) (k / Nat.gcd j k) hd
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left j k), Nat.mul_div_cancel' (Nat.gcd_dvd_right j k)] at h

end ATK.GramCorrelacao

#print axioms ATK.GramCorrelacao.G_escala
#print axioms ATK.GramCorrelacao.C_escala
#print axioms ATK.GramCorrelacao.coprimos_reduzidos
#print axioms ATK.GramCorrelacao.G_mdc
#print axioms ATK.GramCorrelacao.C_mdc
