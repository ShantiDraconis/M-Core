import ATK.BealRegularExponentResidual20261230
namespace ATK.BealFermatDescent
open ATK.BealReduction

/-- The common power divisor of the two summands is preserved in the exact
residual ratio over each prime dividing the output. -/
theorem output_prime_neg_one_power {p d a b c x y z : ℕ}
    (hp : p.Prime) (hd : 0<d) (hx : d∣x) (hy : d∣y)
    (hxp : 0<x) (hyp : 0<y) (hz : 0<z) (hab : a.Coprime b)
    (he : a^x+b^y=c^z) (hpc : p∣c) :
    ∃ t : ZMod p, t^d = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hb : ¬p∣b := fun hpb => hp.not_dvd_one (by
    rw [←hab.gcd_eq_one]
    exact Nat.dvd_gcd (primo_bc_divide_a hp hyp hz he hpb hpc) hpb)
  have hbz : (b : ZMod p)≠0 := fun hh => hb ((ZMod.natCast_eq_zero_iff b p).mp hh)
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  let A := (a : ZMod p)^u
  let B := (b : ZMod p)^v
  have hB : B ≠ 0 := pow_ne_zero _ hbz
  have he' := congrArg (fun n : ℕ => (n : ZMod p)) he
  have hc : (c : ZMod p)=0 := (ZMod.natCast_eq_zero_iff c p).mpr hpc
  have hres : A^d+B^d=0 := by
    change ((a : ZMod p)^u)^d+((b : ZMod p)^v)^d=0
    rw [←pow_mul,←pow_mul,mul_comm u d,mul_comm v d]
    simpa only [Nat.cast_add,Nat.cast_pow,hc,zero_pow hz.ne'] using he'
  refine ⟨A/B,?_⟩
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero _ hB)).mpr
  linear_combination hres

/-- Exact 2-primary order obstruction: if both summand exponents are
divisible by 2^k, every odd output prime is 1 modulo 2^(k+1).
The exact order is recovered, not approximated. -/
theorem output_prime_two_power_support {p k a b c x y z : ℕ}
    (hp : p.Prime) (hpodd : 2<p) (hx : 2^k∣x) (hy : 2^k∣y)
    (hxp : 0<x) (hyp : 0<y) (hz : 0<z) (hab : a.Coprime b)
    (he : a^x+b^y=c^z) (hpc : p∣c) :
    2^(k+1)∣p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (2<p) := ⟨hpodd⟩
  obtain ⟨t,ht⟩ := output_prime_neg_one_power hp (pow_pos (by decide) k) hx hy hxp hyp hz hab he hpc
  have ht0 : t≠0 := by
    intro hz0
    rw [hz0,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at ht
    exact neg_ne_zero.mpr one_ne_zero ht.symm
  have ht1 : t^(2^(k+1))=1 := by
    rw [pow_succ, pow_mul,ht]
    ring
  have hd : orderOf t ∣ 2^(k+1) := orderOf_dvd_of_pow_eq_one ht1
  obtain ⟨j,hj,heq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd
  have hjk : j=k+1 := by
    by_contra hn
    have hle : j≤k := by omega
    have hdiv : orderOf t∣2^k := by
      rw [heq]
      exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr hle
    have hone := orderOf_dvd_iff_pow_eq_one.mp hdiv
    rw [ht] at hone
    exact ZMod.neg_one_ne_one hone
  have hh : orderOf t = 2^(k+1) := heq.trans (congrArg (fun j : ℕ => 2^j) hjk)
  rw [←hh]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ht0)

/-- All previous residual filters plus the universally valid 2-primary
prime-spectrum restriction on the output. -/
def OutputPrimeSpectrumRestriction (c x y : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → 2<p → 2^k∣x → 2^k∣y → p∣c → 2^(k+1)∣p-1

theorem output_prime_spectrum_of_solution {a b c x y z : ℕ}
    (hxp : 0<x) (hyp : 0<y) (hz : 0<z) (hab : a.Coprime b)
    (he : a^x+b^y=c^z) : OutputPrimeSpectrumRestriction c x y :=
  fun p k hp hodd hx hy hpc => output_prime_two_power_support hp hodd hx hy hxp hyp hz hab he hpc

#print axioms output_prime_neg_one_power
#print axioms output_prime_two_power_support
#print axioms output_prime_spectrum_of_solution
end ATK.BealFermatDescent
