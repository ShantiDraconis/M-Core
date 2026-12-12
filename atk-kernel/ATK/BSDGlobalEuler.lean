import ATK.BSDEulerPointCount
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-! A single prime-power coefficient of the genuine Euler product over ℚ. -/
namespace ATK.BSDGlobalEuler

open ArithmeticFunction Filter
open IsDedekindDomain NumberField
open ATK.BSDEulerLocalCoefficients

private theorem mul_apply_of_right_trivial (f g : ArithmeticFunction ℤ) (n : ℕ)
    (h : ∀ d : ℕ, d ∣ n → g d = (1 : ArithmeticFunction ℤ) d) :
    (f * g) n = f n := by
  calc
    (f * g) n = (f * 1) n := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      apply Finset.sum_congr rfl
      intro a ha
      rw [h a.2 (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ha))]
    _ = f n := by rw [mul_one]

/-- No other prime contributes to a coefficient at a power of the distinguished prime. -/
theorem eulerProduct_primePower {ι : Type*} (q : ι → ℕ)
    (hq : ∀ j, (q j).Prime) (hI : Function.Injective q)
    (S : ι → PowerSeries ℤ) (hS : ∀ j, (S j).constantCoeff = 1)
    (i : ι) (k : ℕ) :
    eulerProduct (fun j => ofPowerSeries (q j) (S j)) (q i ^ k) =
      (S i).coeff k := by
  classical
  let _ : Northcott q := ⟨fun b => (Set.finite_Iic b).preimage hI.injOn⟩
  let f := fun j => ofPowerSeries (q j) (S j)
  have htriv (j : ι) (hji : j ≠ i) (d : ℕ) (hd : d ∣ q i ^ k) :
      f j d = (1 : ArithmeticFunction ℤ) d := by
    by_cases hd1 : d = 1
    · subst d
      simp [f, hS]
    · rw [one_apply_ne hd1]
      change ofPowerSeries (q j) (S j) d = 0
      rw [ofPowerSeries_apply (hq j).one_lt, Function.extend_apply', Pi.zero_apply]
      rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hd1 (by simpa using ha.symm)
      have hjd : q j ∣ d := ha ▸ dvd_pow_self (q j) ha0
      exact hji (hI ((Nat.prime_dvd_prime_iff_eq (hq j) (hq i)).mp
        ((hq j).dvd_of_dvd_pow (hjd.trans hd))))
  have hprod (t : Finset ι) (ht : i ∉ t) (d : ℕ) (hd : d ∣ q i ^ k) :
      (∏ j ∈ t, f j) d = (1 : ArithmeticFunction ℤ) d := by
    induction t using Finset.induction_on generalizing d with
    | empty => simp
    | insert j t hj ih =>
      have hji : j ≠ i := fun h => ht (h ▸ Finset.mem_insert_self _ _)
      have hit : i ∉ t := fun h => ht (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hj, mul_apply_of_right_trivial _ _ _ (fun e he => ih hit e (he.trans hd))]
      exact htriv j hji d hd
  obtain ⟨t, ht, hit⟩ := ((tendsTo_eulerProduct_ofPowerSeries q S hS (q i ^ k)).and
    ((eventually_ge_atTop ({i} : Finset ι)).mono (fun _ hh => hh (Finset.mem_singleton_self i)))).exists
  change (∏ j ∈ t, f j) (q i ^ k) = eulerProduct f (q i ^ k) at ht
  rw [← ht, ← Finset.insert_erase hit, Finset.prod_insert (Finset.notMem_erase _ _),
    mul_apply_of_right_trivial _ _ _ (hprod (t.erase i) (Finset.notMem_erase _ _))]
  exact ofPowerSeries_apply_pow (hq i).one_lt (S i) k

abbrev RatPlace := HeightOneSpectrum (𝓞 ℚ)

noncomputable def primeOf (v : RatPlace) : ℕ :=
  (Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes).val

theorem primeOf_prime (v : RatPlace) : (primeOf v).Prime :=
  (Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes).property

theorem primeOf_injective : Function.Injective primeOf := by
  intro v w h
  apply Rat.HeightOneSpectrum.primesEquiv.injective
  exact Subtype.ext h

theorem residueCard_eq_prime (v : RatPlace) :
    residueCard (v.adicCompletionIntegers ℚ) = primeOf v := by
  let p := (Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes)
  let _ : Fact (Nat.Prime p.val) := ⟨p.property⟩
  let e := IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  exact (Nat.card_congr (e.trans PadicInt.residueField).toEquiv).trans (Nat.card_zmod _)

private noncomputable def localSeries (E : WeierstrassCurve ℚ) (v : RatPlace) : PowerSeries ℤ :=
  (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)

private theorem localSeries_constant (E : WeierstrassCurve ℚ) (v : RatPlace) :
    (localSeries E v).constantCoeff = 1 := by
  simp [localSeries, WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]

private theorem lFunction_eq_euler (E : WeierstrassCurve ℚ) :
    E.LFunction = eulerProduct (fun v => ofPowerSeries (primeOf v) (localSeries E v)) := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext v
  unfold WeierstrassCurve.localEulerFactor
  rw [show Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = primeOf v from
    residueCard_eq_prime v]
  rfl

theorem lFunction_primePower (E : WeierstrassCurve ℚ) (v : RatPlace) (k : ℕ) :
    E.LFunction (primeOf v ^ k) =
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor
        (v.adicCompletionIntegers ℚ) (primeOf v ^ k) := by
  rw [lFunction_eq_euler, eulerProduct_primePower primeOf primeOf_prime
    primeOf_injective (localSeries E) (localSeries_constant E) v k]
  change _ = ofPowerSeries (residueCard (v.adicCompletionIntegers ℚ)) (localSeries E v) (primeOf v ^ k)
  rw [residueCard_eq_prime, ofPowerSeries_apply_pow (primeOf_prime v).one_lt]

theorem lFunction_multiplicative (E : WeierstrassCurve ℚ) : E.LFunction.IsMultiplicative := by
  rw [lFunction_eq_euler]
  apply isMultiplicative_eulerProduct
  intro v
  exact isMultiplicative_ofPowerSeries_of_isPrimePow _ (primeOf_prime v).isPrimePow _
    (localSeries_constant E v)

theorem lFunction_primePower_bound (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (E.LFunction (p ^ k)).natAbs ≤ p ^ (2 * k) := by
  let v : RatPlace := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  have hv : primeOf v = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp⟩)
  have hc : residueCard (v.adicCompletionIntegers ℚ) = p := (residueCard_eq_prime v).trans hv
  have h := ATK.BSDEulerPointCount.local_bound (v.adicCompletionIntegers ℚ)
    (E.baseChange (v.adicCompletion ℚ)) (by rw [hc]; exact hp.two_le) k
  rw [hc] at h
  rw [← hv, lFunction_primePower, hv]
  exact h

end ATK.BSDGlobalEuler

#print axioms ATK.BSDGlobalEuler.eulerProduct_primePower
#print axioms ATK.BSDGlobalEuler.residueCard_eq_prime
#print axioms ATK.BSDGlobalEuler.lFunction_primePower
#print axioms ATK.BSDGlobalEuler.lFunction_multiplicative
#print axioms ATK.BSDGlobalEuler.lFunction_primePower_bound
