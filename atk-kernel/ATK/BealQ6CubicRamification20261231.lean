import ATK.BealOddPrimeFactor20261231

namespace ATK.BealQ6CubicRamification
open ATK.BealFermatDescent ATK.BealOddPrimeFactor

theorem cube_mod_nine (a : ℕ) : a^3 % 9 = 0 ∨ a^3 % 9 = 1 ∨ a^3 % 9 = 8 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 9)
  have hcases : a%9=0 ∨ a%9=1 ∨ a%9=2 ∨ a%9=3 ∨ a%9=4 ∨ a%9=5 ∨ a%9=6 ∨ a%9=7 ∨ a%9=8 := by omega
  rcases hcases with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem unit_sixth_mod_nine (a : ℕ) (h : ¬ 3 ∣ a) : a^6 ≡ 1 [MOD 9] := by
  change a^6 % 9 = 1
  rw [Nat.pow_mod]
  have ha : a%3≠0 := fun hh => h (Nat.dvd_iff_mod_eq_zero.mpr hh)
  have hm : (a%9)%3≠0 := by rwa [Nat.mod_mod_of_dvd a (by decide : 3∣9)]
  have hcases : a%9=1 ∨ a%9=2 ∨ a%9=4 ∨ a%9=5 ∨ a%9=7 ∨ a%9=8 := by omega
  rcases hcases with hh|hh|hh|hh|hh|hh <;> rw [hh]

theorem odd_pow_mod_three (a n : ℕ) (hn : n % 2 = 1) : a^n ≡ a [MOD 3] := by
  have hc : a^2*a ≡ a [MOD 3] := by
    change (a^2*a)%3=a%3
    rw [Nat.mul_mod, Nat.pow_mod]
    have h := Nat.mod_lt a (by decide : 0<3)
    have hh : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
    rcases hh with hh|hh|hh <;> rw [hh] <;> decide
  obtain ⟨k,hk⟩ : ∃ k, n=2*k+1 := ⟨n/2,by omega⟩
  subst n
  clear hn
  induction k with
  | zero => simpa using Nat.ModEq.refl a
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
    exact ((ih.mul (Nat.ModEq.refl (a^2))).trans (by simpa [mul_comm] using hc))

/-- On a genuinely primitive Q6 signature (3,p,p), an unramified
solution with 3 dividing the cubic base and p ≡ 1 mod 6 requires
p ≡ 1 mod 9. All exponents and bases, not merely bounded candidates. -/
theorem q6_cubic_unramified_mod_nine
    {a b c p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime)
    (hp6 : p%6=1) (ha3 : 3∣a) (hab : a.Coprime b) (hpa : ¬p∣a)
    (he : a^3+b^p=c^p) : p%9=1 := by
  have hpn : p%2=1 := by omega
  have hb3 : ¬3∣b := by
    intro h
    have hh := Nat.dvd_gcd ha3 h
    rw [hab.gcd_eq_one] at hh
    norm_num at hh
  have he3 := congrArg (fun n : ℕ => n%3) he
  rw [Nat.add_mod,Nat.pow_mod a 3,Nat.dvd_iff_mod_eq_zero.mp ha3] at he3
  norm_num at he3
  have hpow : b^p ≡ c^p [MOD 3] := by
    change b^p%3=c^p%3
    exact he3
  have hcb3 : c ≡ b [MOD 3] :=
    ((odd_pow_mod_three c p hpn).symm.trans hpow.symm).trans (odd_pow_mod_three b p hpn)
  obtain ⟨r,s,_,_,_,hc,hG,_⟩ :=
    difference_unramified_split hp (by decide : 3≠0) ha hb hab hpa he
  have hr3 : 3∣r := by
    change c%3=b%3 at hcb3
    rw [hc,Nat.add_mod,Nat.pow_mod r 3] at hcb3
    have hr := Nat.mod_lt r (by decide : 0<3)
    have hb := Nat.mod_lt b (by decide : 0<3)
    rw [Nat.dvd_iff_mod_eq_zero]
    have hrs : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
    have hbs : b%3=0 ∨ b%3=1 ∨ b%3=2 := by omega
    rcases hrs with hr|hr|hr <;> rcases hbs with hb|hb|hb <;> simp_all
  obtain ⟨u,hu⟩ := hr3
  have hrd : 9∣r^3 := by rw [hu]; exact ⟨3*u^3,by ring⟩
  have hcb : c ≡ b [MOD 9] := by
    rw [hc,Nat.ModEq,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hrd,add_zero,Nat.mod_mod]
  have hpSucc : p-1+1=p := by have := hp.one_lt; omega
  have hGmod := geometricDifference_mod hcb (p-1)
  rw [hpSucc,hG] at hGmod
  have hp6m : p-1=6*(p/6) := by omega
  have hbp : b^(p-1) ≡ 1 [MOD 9] := by
    rw [hp6m,pow_mul]
    simpa using (unit_sixth_mod_nine b hb3).pow (p/6)
  have hpmod : s^3 ≡ p [MOD 9] := hGmod.trans (by simpa using (Nat.ModEq.refl p).mul hbp)
  change s^3 % 9=p%9 at hpmod
  rcases cube_mod_nine s with hz|h1|h8
  · have hp3 : p%3=0 := by omega
    omega
  · omega
  · omega

theorem q6_cubic_forces_ramification
    {a b c p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime)
    (hp6 : p%6=1) (hp9 : p%9=4 ∨ p%9=7) (ha3 : 3∣a)
    (hab : a.Coprime b) (he : a^3+b^p=c^p) : p∣a := by
  by_contra hpa
  have h := q6_cubic_unramified_mod_nine ha hb hp hp6 ha3 hab hpa he
  omega

theorem q6_cubic_forces_seven_or_thirteen
    {a b c : ℕ} (ha : 0<a) (hb : 0<b) (ha3 : 3∣a) (hab : a.Coprime b) :
    (a^3+b^7=c^7 → 7∣a) ∧ (a^3+b^13=c^13 → 13∣a) :=
  ⟨q6_cubic_forces_ramification ha hb (by decide) (by decide) (by decide) ha3 hab,
   q6_cubic_forces_ramification ha hb (by decide) (by decide) (by decide) ha3 hab⟩

#print axioms cube_mod_nine
#print axioms unit_sixth_mod_nine
#print axioms odd_pow_mod_three
#print axioms q6_cubic_unramified_mod_nine
#print axioms q6_cubic_forces_ramification
#print axioms q6_cubic_forces_seven_or_thirteen
end ATK.BealQ6CubicRamification
