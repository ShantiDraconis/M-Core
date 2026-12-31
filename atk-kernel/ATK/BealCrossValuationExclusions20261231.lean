import ATK.BealCrossInitialValuations20261231
namespace ATK.BealSignedSumSpectrum

theorem actual_odd_difference_initial_exponent_bound {A B C x g p : ℕ}
    (hp : p.Prime) (hpo : Odd p) (hg : 0<g)
    (ha : 0<A) (hBC : B<C) (hcop : B.Coprime C) (he : A^x+B^g=C^g)
    (hpd : p∣C-B) :
    p^(x-padicValNat p g)∣C-B := by
  letI : Fact p.Prime := ⟨hp⟩
  have hsub : C^g-B^g=A^x := by omega
  have hinit : C-B∣A^x := by rw [←hsub]; exact Nat.sub_dvd_pow_sub_pow C B g
  have hpA := hp.dvd_of_dvd_pow (dvd_trans hpd hinit)
  have hv := actual_odd_difference_initial_valuation hp hpo hg hBC hcop he hpd
  have hval : 1≤padicValNat p A := (padicValNat_dvd_iff_le ha.ne').mp (by simpa using hpA)
  have hmul : x≤x*padicValNat p A := by simpa using Nat.mul_le_mul_left x hval
  exact (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hBC)).mpr (by omega)

/-- Any single nonzero residue in the three exact independent-order
valuation coordinates excludes the original primitive equation. -/
theorem actual_three_orientation_residue_exclusion
    {a b c x y z g h k p q r : ℕ} (hg : Odd g) (hh : 0<h) (hk : 0<k)
    (hgx : g∣x) (hgy : g∣y) (hhy : h∣y) (hhz : h∣z) (hkx : k∣x) (hkz : k∣z)
    (hp : p.Prime) (hpo : Odd p) (hq : q.Prime) (hqo : Odd q)
    (hr : r.Prime) (hro : Odd r)
    (hc : 0<c) (ha : 0<a) (hb : 0<b)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hpd : p∣a^(x/g)+b^(y/g))
    (hqd : q∣c^(z/h)-b^(y/h))
    (hrd : r∣c^(z/k)-a^(x/k))
    (hres :
       ¬ z∣padicValNat p (a^(x/g)+b^(y/g))+padicValNat p g ∨
       ¬ x∣padicValNat q (c^(z/h)-b^(y/h))+padicValNat q h ∨
       ¬ y∣padicValNat r (c^(z/k)-a^(x/k))+padicValNat r k) :
    a^x+b^y≠c^z := by
  intro he
  obtain ⟨hs,hd₁,hd₂⟩ := actual_three_orientation_initial_valuation hg hh hk
    hgx hgy hhy hhz hkx hkz hp hpo hq hqo hr hro hc ha hb hab hac hbc he hpd hqd hrd
  rcases hres with h|h|h
  · exact h ⟨_,hs.symm⟩
  · exact h ⟨_,hd₁.symm⟩
  · exact h ⟨_,hd₂.symm⟩

#print axioms actual_odd_difference_initial_exponent_bound
#print axioms actual_three_orientation_residue_exclusion
end ATK.BealSignedSumSpectrum
