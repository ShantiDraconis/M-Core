import ATK.BealOddSumRamifiedSupport20261231

namespace ATK.BealOddRamifiedFactor

/-- The odd factors are kept with their multiplicities (no squarefree
collapse of the shared order). -/
def oddOrderFactors (g : ℕ) : List ℕ :=
  g.primeFactorsList.filter (fun p=>p != 2)

theorem odd_filter_prod_dvd (xs : List ℕ) :
    (xs.filter (fun p=>p != 2)).prod ∣ xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    by_cases h : p=2
    · simp [h]
      exact dvd_trans ih (dvd_mul_left _ _)
    · simp [h]
      exact Nat.mul_dvd_mul_left p ih

theorem actual_sum_odd_part_support
    {a b c x y z : ℕ} (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hab : a.Coprime b)
    (he : a^x+b^y=c^z) :
    (oddOrderFactors (Nat.gcd x y)).length ≤ c.primeFactors.card := by
  let g := Nat.gcd x y
  let os := oddOrderFactors g
  have hg : g≠0 := (Nat.gcd_pos_of_pos_left y hx).ne'
  have hdiv : os.prod∣g := by
    have hh := odd_filter_prod_dvd g.primeFactorsList
    rw [Nat.prod_primeFactorsList hg] at hh
    exact hh
  obtain ⟨u,hu⟩ := dvd_trans hdiv (Nat.gcd_dvd_left x y)
  obtain ⟨v,hv⟩ := dvd_trans hdiv (Nat.gcd_dvd_right x y)
  have hu0 : 0<u := by
    by_contra! h
    have hh : u=0 := by omega
    rw [hh,mul_zero] at hu
    omega
  have hv0 : 0<v := by
    by_contra! h
    have hh : v=0 := by omega
    rw [hh,mul_zero] at hv
    omega
  have hm : ∀ p∈os,p.Prime ∧ Odd p := by
    intro p hp
    have hh := List.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactorsList hh.1
    exact ⟨hpp,hpp.odd_of_ne_two (by simpa using hh.2)⟩
  have he' : a^(os.prod*u)+b^(os.prod*v)=c^z := by rw [←hu,←hv];exact he
  exact actual_odd_sum_order_support os ha hb hc hz hu0 hv0 hab hm he'

/-- Exact simultaneous restriction on the three original exponent pairs.
Both difference orientations allow ramification and every shared factor,
with at most one dyadic loss; the sum orientation counts the full odd
factor list. This is necessary for every actual primitive equation with
both summand bases at least two, not a proposed substitute for the
universal Beal exclusion. -/
theorem primitive_integral_order_vector
    {a b c x y z : ℕ} (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hab : a.Coprime b)
    (he : a^x+b^y=c^z) :
    ((Nat.gcd y z).primeFactorsList.length ≤ a.primeFactors.card+
      (if 2∈(Nat.gcd y z).primeFactorsList then 1 else 0)) ∧
    ((Nat.gcd x z).primeFactorsList.length ≤ b.primeFactors.card+
      (if 2∈(Nat.gcd x z).primeFactorsList then 1 else 0)) ∧
    (oddOrderFactors (Nat.gcd x y)).length ≤ c.primeFactors.card := by
  refine ⟨actual_gcd_multiplicity_le_support_with_dyadic_loss (by omega) hb hx hy hab he,?_,?_⟩
  · exact actual_gcd_multiplicity_le_support_with_dyadic_loss (by omega) ha hy hx hab.symm
      (by simpa [add_comm] using he)
  · exact actual_sum_odd_part_support ha hb hc hx hy hz hab he

#print axioms odd_filter_prod_dvd
#print axioms actual_sum_odd_part_support
#print axioms primitive_integral_order_vector
end ATK.BealOddRamifiedFactor
