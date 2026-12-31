import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact local lifting obstruction for the genuine integer-power equation.
All powers and quadratic tails are retained. This does not construct a global
integer solution of a^x+b^y=c^z. -/
namespace ATK.BealLocalPadicLift

theorem power_taylor_integral (a h : ℤ) (e : ℕ) :
    ∃ R : ℤ, (a+h)^(e+1) = a^(e+1) + ((e:ℤ)+1)*a^e*h + h^2*R := by
  induction e with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ e ih =>
    obtain ⟨R,hR⟩ := ih
    refine ⟨(a+h)*R+((e:ℤ)+1)*a^e, ?_⟩
    push_cast
    rw [pow_succ (a+h) (e+1), hR, pow_succ a (e+1), pow_succ a e]
    ring

/-- A single non-singular coordinate produces a coherent next layer. The
inverse of the derivative is an independent residue witness, not an
assumption of solvability beyond the current layer. -/
theorem lift_one_coordinate (p A c u : ℤ) (e k : ℕ)
    (hF : p^(k+1) ∣ A-c^(e+1))
    (hu : (((e:ℤ)+1)*c^e*u) ≡ 1 [ZMOD p]) :
    ∃ c' : ℤ, c' ≡ c [ZMOD p^(k+1)] ∧
      p^(k+2) ∣ A-c'^(e+1) ∧
      (((e:ℤ)+1)*c'^e*u) ≡ 1 [ZMOD p] := by
  obtain ⟨q,hq⟩ := hF
  obtain ⟨v,hv⟩ := hu.dvd
  let m := p^(k+1)
  let z := m*q*u
  obtain ⟨R,hR⟩ := power_taylor_integral c z e
  have hc : c+z ≡ c [ZMOD m] := by
    dsimp [z]
    rw [show m*q*u=m*(q*u) by ring, Int.add_modulus_mul_modEq_iff]
  refine ⟨c+z,hc,?_,?_⟩
  · refine ⟨q*v-p^k*(q*u)^2*R,?_⟩
    calc
      A-(c+z)^(e+1) = (A-c^(e+1))-((e:ℤ)+1)*c^e*z-z^2*R := by rw [hR]; ring
      _ = m*q*(1-((e:ℤ)+1)*c^e*u)-m^2*(q*u)^2*R := by rw [hq]; dsimp [z,m]; ring
      _ = p^(k+2)*(q*v-p^k*(q*u)^2*R) := by
        rw [hv]
        dsimp [m]
        rw [show k+2=(k+1)+1 by rfl, pow_succ p (k+1), pow_succ p k]
        ring
  · have hp : p ∣ m := by dsimp [m]; rw [pow_succ]; exact dvd_mul_left _ _
    have hcp := hc.of_dvd hp
    have h := ((hcp.pow e).mul_left ((e:ℤ)+1)).mul_right u
    exact h.trans hu

/-- Every finite layer exists with the original output residue and fixed
inputs; this is stronger than a finite search at a chosen cutoff. -/
theorem all_layers_fixed_inputs (p A c u : ℤ) (e : ℕ)
    (hF : p ∣ A-c^(e+1))
    (hu : (((e:ℤ)+1)*c^e*u) ≡ 1 [ZMOD p]) :
    ∀ k : ℕ, ∃ c' : ℤ, c' ≡ c [ZMOD p] ∧
      p^(k+1) ∣ A-c'^(e+1) ∧
      (((e:ℤ)+1)*c'^e*u) ≡ 1 [ZMOD p] := by
  intro k
  induction k with
  | zero => exact ⟨c,Int.ModEq.rfl,by simpa using hF,hu⟩
  | succ k ih =>
    obtain ⟨d,hd,hF',hu'⟩ := ih
    obtain ⟨d',hc,hF'',hu''⟩ := lift_one_coordinate p A d u e k hF' hu'
    have hp : p ∣ p^(k+1) := by rw [pow_succ]; exact dvd_mul_left _ _
    exact ⟨d',(hc.of_dvd hp).trans hd,hF'',hu''⟩

theorem actual_power_equation_all_layers (p a b c u : ℤ) (x y e : ℕ)
    (hF : p ∣ a^x+b^y-c^(e+1))
    (hu : (((e:ℤ)+1)*c^e*u) ≡ 1 [ZMOD p]) :
    ∀ k : ℕ, ∃ c' : ℤ, c' ≡ c [ZMOD p] ∧
      p^(k+1) ∣ a^x+b^y-c'^(e+1) :=
  fun k => by
    obtain ⟨d,hd,hF',_⟩ := all_layers_fixed_inputs p (a^x+b^y) c u e hF hu k
    exact ⟨d,hd,hF'⟩

/-- Any one of the three non-singular coordinates suffices. Fixed other
coordinates retain their exact values, and all three base residues persist. -/
theorem any_coordinate_all_layers (p a b c : ℤ) (x y z : ℕ)
    (hF : p ∣ a^(x+1)+b^(y+1)-c^(z+1))
    (hu : (∃ u : ℤ, (((x:ℤ)+1)*a^x*u) ≡ 1 [ZMOD p]) ∨
      (∃ u : ℤ, (((y:ℤ)+1)*b^y*u) ≡ 1 [ZMOD p]) ∨
      (∃ u : ℤ, (((z:ℤ)+1)*c^z*u) ≡ 1 [ZMOD p])) :
    ∀ k : ℕ, ∃ a' b' c' : ℤ, a' ≡ a [ZMOD p] ∧ b' ≡ b [ZMOD p] ∧
      c' ≡ c [ZMOD p] ∧ p^(k+1) ∣ a'^(x+1)+b'^(y+1)-c'^(z+1) := by
  intro k
  rcases hu with ⟨u,hu⟩ | ⟨u,hu⟩ | ⟨u,hu⟩
  · have hA : p ∣ c^(z+1)-b^(y+1)-a^(x+1) := by
      convert Int.dvd_neg.mpr hF using 1 <;> ring
    obtain ⟨d,hd,h, _⟩ := all_layers_fixed_inputs p (c^(z+1)-b^(y+1)) a u x hA hu k
    refine ⟨d,b,c,hd,Int.ModEq.rfl,Int.ModEq.rfl,?_⟩
    convert Int.dvd_neg.mpr h using 1 <;> ring
  · have hB : p ∣ c^(z+1)-a^(x+1)-b^(y+1) := by
      convert Int.dvd_neg.mpr hF using 1 <;> ring
    obtain ⟨d,hd,h, _⟩ := all_layers_fixed_inputs p (c^(z+1)-a^(x+1)) b u y hB hu k
    refine ⟨a,d,c,Int.ModEq.rfl,hd,Int.ModEq.rfl,?_⟩
    convert Int.dvd_neg.mpr h using 1 <;> ring
  · obtain ⟨d,hd,h⟩ := actual_power_equation_all_layers p a b c u (x+1) (y+1) z hF hu k
    exact ⟨a,b,d,Int.ModEq.rfl,Int.ModEq.rfl,hd,h⟩

/-- The historical mixed (3,5,7) candidate at p=11 never encounters an
obstruction consisting only of this prime's finite unit residue tests. -/
theorem mixed_357_unit_at_all_11_layers :
    ∀ k : ℕ, ∃ c' : ℤ, c' ≡ 8 [ZMOD 11] ∧ ¬ (11:ℤ) ∣ c' ∧
      (11:ℤ)^(k+1) ∣ (1:ℤ)^3+(1:ℤ)^5-c'^7 := by
  intro k
  have hF : (11:ℤ) ∣ (1:ℤ)^3+(1:ℤ)^5-(8:ℤ)^7 := by norm_num
  have hu : (((6:ℕ):ℤ)+1)*(8:ℤ)^6*(10:ℤ) ≡ 1 [ZMOD 11] := by decide
  obtain ⟨d,hd,h⟩ := actual_power_equation_all_layers 11 1 1 8 10 3 5 6 hF hu k
  exact ⟨d,hd,fun h' => (by norm_num : ¬ (11:ℤ) ∣ 8) (hd.dvd_iff.mp h'),h⟩

#print axioms any_coordinate_all_layers
#print axioms mixed_357_unit_at_all_11_layers
#print axioms power_taylor_integral
#print axioms lift_one_coordinate
#print axioms all_layers_fixed_inputs
#print axioms actual_power_equation_all_layers
end ATK.BealLocalPadicLift
