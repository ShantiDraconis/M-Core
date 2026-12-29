import ATK.BealQ4QuarticSupport

namespace ATK.BealFermatDescent

set_option maxHeartbeats 1500000

/-- The completed-square identity is an exact factorization, not the
Sophie Germain identity. The factors are positive and coprime after halving. -/
theorem q4_cubic_coprime_factor_split {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) :
    ∃ u s f g : ℕ, 0<u ∧ 0<s ∧ s.Coprime 6 ∧
      a=6*u*s ∧ c=b+432*u^4 ∧
      0<f ∧ 0<g ∧ f<g ∧ f.Coprime g ∧
      f+g=s^2 ∧ g=f+b+216*u^4 ∧ f*g=3888*u^8 := by
  obtain ⟨u,s,hu,hs,hsc,hA,hC,hS⟩ := q4_cubic_even_exact ha hb ha2 hab heq
  let B := b+216*u^4
  have hsq : s^4=B^2+15552*u^8 := by dsimp [B]; nlinarith [hS]
  have hlt : B<s^2 := by
    have hp : 0<15552*u^8 := by positivity
    by_contra hn
    have hle : s^2≤B := by omega
    have hh := Nat.pow_le_pow_left hle 2
    nlinarith [hsq]
  have hb2 : b%2=1 := by
    by_contra hn
    have h := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr ha2 : 2∣a)
      (Nat.dvd_iff_mod_eq_zero.mpr (by omega) : 2∣b)
    rw [hab.gcd_eq_one] at h
    norm_num at h
  have hs2 : s%2=1 := by
    by_contra hn
    have h := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega) : 2∣s)
      (by decide : 2∣6)
    rw [hsc.gcd_eq_one] at h
    norm_num at h
  have hB2 : B%2=1 := by
    dsimp [B]
    omega
  have hss2 : (s^2)%2=1 := by rw [Nat.pow_mod,hs2]
  let f := (s^2-B)/2
  let g := f+B
  have hf2 : 2*f+B=s^2 := by dsimp [f]; omega
  have hf : 0<f := by omega
  have hg : 0<g := by dsimp [g]; omega
  have hfg : f*g=3888*u^8 := by
    have hsum : f+g=s^2 := by dsimp [g]; omega
    have hdiff : g=f+B := rfl
    nlinarith [congrArg (fun n : ℕ => n*n) hsum,
      congrArg (fun n : ℕ => n*n) hdiff, hsq]
  have hcop : f.Coprime g := by
    apply Nat.coprime_of_dvd
    intro p hp hpf hpg
    have hpB : p∣B := by
      have h := Nat.dvd_sub hpg hpf
      have he : g-f=B := by dsimp [g]; omega
      rwa [he] at h
    have hprod : p∣3888*u^8 := by rw [←hfg]; exact dvd_mul_of_dvd_left hpf _
    have hpu6 : p∣6*u := by
      rcases hp.dvd_mul.mp hprod with h|h
      · have h' : p∣2^4*3^5 := by norm_num; exact h
        rcases hp.dvd_mul.mp h' with hh|hh
        · exact dvd_mul_of_dvd_left (dvd_trans (hp.dvd_of_dvd_pow hh) (by decide : 2∣6)) _
        · exact dvd_mul_of_dvd_left (dvd_trans (hp.dvd_of_dvd_pow hh) (by decide : 3∣6)) _
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _
    have hpa : p∣a := by rw [hA]; exact dvd_mul_of_dvd_left hpu6 _
    have hpu216 : p∣216*u^4 := by
      rcases hp.dvd_mul.mp hpu6 with h|h
      · exact dvd_mul_of_dvd_left (dvd_trans h (by decide : 6∣216)) _
      · exact dvd_mul_of_dvd_right (dvd_pow h (by decide : 4≠0)) _
    have hpb : p∣b := by
      have h := Nat.dvd_sub hpB hpu216
      have he : B-216*u^4=b := by dsimp [B]; omega
      rwa [he] at h
    have h := Nat.dvd_gcd hpa hpb
    rw [hab.gcd_eq_one] at h
    exact hp.not_dvd_one h
  refine ⟨u,s,f,g,hu,hs,hsc,hA,hC,hf,hg,?_,hcop,?_,?_,hfg⟩
  · dsimp [g,B]; omega
  · dsimp [g]; omega
  · dsimp [g,B]; omega

#print axioms q4_cubic_coprime_factor_split

/-- Exact prime support of the two factors: no congruence assumption. -/
theorem q4_factor_prime_support {p u f g : ℕ} (hp : p.Prime)
    (hfg : f*g=3888*u^8) : (p∣f ∨ p∣g) ↔ p∣6*u := by
  rw [←hp.dvd_mul,hfg]
  constructor
  · intro hprod
    rcases hp.dvd_mul.mp hprod with h|h
    · have h' : p∣2^4*3^5 := by norm_num; exact h
      rcases hp.dvd_mul.mp h' with hh|hh
      · exact dvd_mul_of_dvd_left (dvd_trans (hp.dvd_of_dvd_pow hh) (by decide : 2∣6)) _
      · exact dvd_mul_of_dvd_left (dvd_trans (hp.dvd_of_dvd_pow hh) (by decide : 3∣6)) _
    · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _
  · intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact dvd_mul_of_dvd_left (dvd_trans h (by decide : 6∣3888)) _
    · exact dvd_mul_of_dvd_right (dvd_pow h (by decide : 8≠0)) _

/-- Sophie Germain's identity cannot support the proposed mod-eight rule:
    the prime five divides the factor at (1,1), with coprime inputs. -/
theorem sophie_germain_mod8_counterexample :
    Nat.Coprime 1 1 ∧ Nat.Prime 5 ∧ 5∣(1^2+2*1*1+2*1^2 : ℕ) ∧ 5%8≠1 := by
  decide

def CubicEvenCoprimeFactorParameters (a b c : ℕ) : Prop :=
    ∃ u s f g : ℕ, 0<u ∧ 0<s ∧ s.Coprime 6 ∧
      a=6*u*s ∧ c=b+432*u^4 ∧
      0<f ∧ 0<g ∧ f<g ∧ f.Coprime g ∧
      f+g=s^2 ∧ g=f+b+216*u^4 ∧ f*g=3888*u^8

theorem q4_cubic_factor_iff {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b) :
    a^4+b^3=c^3 ↔ CubicEvenCoprimeFactorParameters a b c := by
  constructor
  · exact q4_cubic_coprime_factor_split ha hb ha2 hab
  · rintro ⟨u,s,f,g,hu,hs,hsc,hA,hC,_,_,_,_,hSum,hDiff,hProd⟩
    apply (q4_cubic_even_iff ha hb ha2 hab).mpr
    refine ⟨u,s,hu,hs,hsc,hA,hC,?_⟩
    have h1 := congrArg (fun n : ℕ => n*n) hSum
    have h2 := congrArg (fun n : ℕ => n*n) hDiff
    nlinarith [h1,h2,hProd]

theorem q4_cubic_signature_factor {a b c u v w : ℕ}
    (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (haeven : 2∣a) (hab : a.Coprime b)
    (heq : a^(4*u)+b^(3*v)=c^(3*w)) :
    CubicEvenCoprimeFactorParameters (a^u) (b^v) (c^w) := by
  have hA2 : (a^u)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hu.ne',Nat.zero_mod]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact heq
  exact q4_cubic_coprime_factor_split (pow_pos ha _) (pow_pos hb _) hA2
    (Nat.Coprime.pow _ _ hab) hnew

def Q4CubicFactorRestriction (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ 2∣a) →
      CubicEvenCoprimeFactorParameters (a^u) (b^v) (c^w)) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ 2∣b) →
      CubicEvenCoprimeFactorParameters (b^u) (a^v) (c^w))

theorem q4_cubic_factor_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (heq : a^x+b^y=c^z) :
    Q4CubicFactorRestriction a b c x y z := by
  intro u v w hu
  constructor
  · rintro ⟨hx,hy,hz,h2⟩
    exact q4_cubic_signature_factor ha hb hu h2 hab (by rw [←hx,←hy,←hz]; exact heq)
  · rintro ⟨hy,hx,hz,h2⟩
    exact q4_cubic_signature_factor hb ha hu h2 hab.symm (by rw [←hx,←hy,←hz,add_comm]; exact heq)

def ExclusaoResidualDescidaQ4ExactFactor : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicFactorRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_fourth_nonresidue_iff_factor :
    ExclusaoResidualDescidaQ4ExactFourthNonresidue ↔ ExclusaoResidualDescidaQ4ExactFactor := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime hfourth _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime hfourth
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime hfourth heq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime hfourth
      (q4_cubic_factor_restriction_of_solution ha hb hab heq) heq

#print axioms q4_factor_prime_support
#print axioms sophie_germain_mod8_counterexample
#print axioms q4_cubic_factor_iff
#print axioms q4_cubic_signature_factor
#print axioms q4_cubic_factor_restriction_of_solution
#print axioms residual_fourth_nonresidue_iff_factor

end ATK.BealFermatDescent
