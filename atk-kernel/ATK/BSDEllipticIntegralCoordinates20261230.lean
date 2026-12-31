import ATK.BSDEllipticProjectiveCoordinates20261230
import Mathlib.Algebra.Polynomial.Div
open Field Classical Polynomial WeierstrassCurve
namespace ATK.BSDEllipticIntegralCoordinates
open ATK.BSDEllipticDegreeParallelogram
open ATK.BSDEllipticDominantCoordinate
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- The scalar between primitive polynomial triples is a nonzero field constant. -/
theorem scalar_primitive_triples
    (A B C₀ T S D : Polynomial K) (hC : C₀≠0) (hD : D≠0)
    (hA : ∀ z : K, C₀.eval z=0 → A.eval z=0 → B.eval z≠0)
    (hT : ∀ z : K, D.eval z=0 → T.eval z=0 → S.eval z≠0)
    (hAT : A*D=T*C₀) (hBS : B*D=S*C₀) :
    ∃ t : K, t≠0 ∧ T=C t*A ∧ S=C t*B ∧ D=C t*C₀ := by
  let r : RatFunc K := algebraMap K[X] (RatFunc K) D /
    algebraMap K[X] (RatFunc K) C₀
  have hc : r.num*C₀=D*r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hC).mpr rfl
  have ha : r.num*A=T*r.denom := by
    apply mul_right_cancel₀ hC
    calc
      r.num*A*C₀ = A*(r.num*C₀) := by ring
      _ = A*(D*r.denom) := by rw [hc]
      _ = (A*D)*r.denom := by ring
      _ = (T*C₀)*r.denom := by rw [hAT]
      _ = T*r.denom*C₀ := by ring
  have hb : r.num*B=S*r.denom := by
    apply mul_right_cancel₀ hC
    calc
      r.num*B*C₀ = B*(r.num*C₀) := by ring
      _ = B*(D*r.denom) := by rw [hc]
      _ = (B*D)*r.denom := by ring
      _ = (S*C₀)*r.denom := by rw [hBS]
      _ = S*r.denom*C₀ := by ring
  have hnum : r.num≠0 := by
    intro hn
    apply mul_ne_zero hD r.denom_ne_zero
    rw [←hc,hn,zero_mul]
  have hnroot : ∀ z : K, r.num.eval z≠0 := by
    intro z hz
    have hden : r.denom.eval z≠0 := by
      intro hd
      obtain ⟨a,b,hab⟩ := r.isCoprime_num_denom
      have hh := congrArg (Polynomial.eval z) hab
      simp [hz,hd] at hh
    have hd := congrArg (Polynomial.eval z) hc
    have ht := congrArg (Polynomial.eval z) ha
    have hs := congrArg (Polynomial.eval z) hb
    simp only [eval_mul,hz,zero_mul] at hd ht hs
    have hd0 := (mul_eq_zero.mp hd.symm).resolve_right hden
    have ht0 := (mul_eq_zero.mp ht.symm).resolve_right hden
    have hs0 := (mul_eq_zero.mp hs.symm).resolve_right hden
    exact hT z hd0 ht0 hs0
  have hdroot : ∀ z : K, r.denom.eval z≠0 := by
    intro z hz
    have hn := hnroot z
    have hc' := congrArg (Polynomial.eval z) hc
    have ha' := congrArg (Polynomial.eval z) ha
    have hb' := congrArg (Polynomial.eval z) hb
    simp only [eval_mul,hz,mul_zero] at hc' ha' hb'
    exact hA z ((mul_eq_zero.mp hc').resolve_left hn)
      ((mul_eq_zero.mp ha').resolve_left hn) ((mul_eq_zero.mp hb').resolve_left hn)
  have hnd : r.num.natDegree=0 := by
    by_contra hn
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root r.num
      (by rw [degree_eq_natDegree hnum]; exact_mod_cast hn)
    exact hnroot z hz
  have hdd : r.denom.natDegree=0 := by
    by_contra hn
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root r.denom
      (by rw [degree_eq_natDegree r.denom_ne_zero]; exact_mod_cast hn)
    exact hdroot z hz
  have hnE : r.num=C (r.num.coeff 0) := eq_C_of_natDegree_eq_zero hnd
  have hdE : r.denom=C (r.denom.coeff 0) := eq_C_of_natDegree_eq_zero hdd
  have hn0 : r.num.coeff 0≠0 := by
    intro he
    exact hnum (by rw [hnE,he,map_zero])
  have hd0 : r.denom.coeff 0≠0 := by
    intro he
    exact r.denom_ne_zero (by rw [hdE,he,map_zero])
  let t := r.num.coeff 0/r.denom.coeff 0
  have ht : t≠0 := div_ne_zero hn0 hd0
  have htd : t*r.denom.coeff 0=r.num.coeff 0 := by exact div_mul_cancel₀ _ hd0
  have htD : C t*r.denom=r.num := by rw [hdE,hnE,←map_mul,htd]
  refine ⟨t,ht,?_,?_,?_⟩
  · apply mul_right_cancel₀ r.denom_ne_zero
    rw [←ha,mul_assoc,mul_comm A,←mul_assoc,htD]
  · apply mul_right_cancel₀ r.denom_ne_zero
    rw [←hb,mul_assoc,mul_comm B,←mul_assoc,htD]
  · apply mul_right_cancel₀ r.denom_ne_zero
    rw [←hc,mul_assoc,mul_comm C₀,←mul_assoc,htD]

section Ring
variable {R : Type*} [CommRing R]
noncomputable def kumD (p q : Polynomial R) : Polynomial R := (X*q-p)^2
noncomputable def kumS (E : WeierstrassCurve R) (p q : Polynomial R) : Polynomial R :=
    2*X*p*(X*q+p)+C E.b₂*X*p*q+C E.b₄*(X*q+p)*q+C E.b₆*q^2
noncomputable def kumT (E : WeierstrassCurve R) (p q : Polynomial R) : Polynomial R :=
    X^2*p^2-C E.b₄*X*p*q-C E.b₆*(X*q+p)*q-C E.b₈*q^2
end Ring

/-- Normalize the numerator to be monic, preserving all polynomial terms. -/
noncomputable def normP (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) : K[X] :=
  C (((k+1:ℕ):K)^2)*(coord E k).num
noncomputable def normQ (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) : K[X] :=
  C (((k+1:ℕ):K)^2)*(coord E k).denom

theorem normP_monic (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    (normP E k).Monic := by
  have hn : ((k+1:ℕ):K)≠0 := by exact_mod_cast (by omega : k+1≠0)
  have hh := generic_all_reduced_leading E k
  change (coord E k).num.leadingCoeff=(coord E k).denom.leadingCoeff/((k+1:ℕ):K)^2 at hh
  unfold Monic normP
  rw [leadingCoeff_mul,leadingCoeff_C,hh,(RatFunc.monic_denom _).leadingCoeff]
  field_simp [hn]

theorem normQ_lc (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    (normQ E k).leadingCoeff=((k+1:ℕ):K)^2 := by
  simp only [normQ,leadingCoeff_mul,leadingCoeff_C,(RatFunc.monic_denom _).leadingCoeff,mul_one]

theorem normP_deg (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    (normP E k).natDegree=(k+1)^2 := by
  have hn : ((k+1:ℕ):K)≠0 := by exact_mod_cast (by omega : k+1≠0)
  unfold normP
  rw [natDegree_mul (C_ne_zero.mpr (pow_ne_zero _ hn)) (num_ne_zero E k),
    natDegree_C,zero_add,degree_square]

theorem normQ_deg (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    (normQ E k).natDegree+1=(k+1)^2 := by
  have hn : ((k+1:ℕ):K)≠0 := by exact_mod_cast (by omega : k+1≠0)
  unfold normQ
  rw [natDegree_mul (C_ne_zero.mpr (pow_ne_zero _ hn)) (coord E k).denom_ne_zero,
    natDegree_C,zero_add,←coord_degree,degree_square]

theorem kumT_monic (E : WeierstrassCurve K) (p q : K[X]) (hp : p.Monic)
    (hd : p.natDegree=q.natDegree+1) : (kumT E p q).Monic := by
  let d := q.natDegree
  let B := q.leadingCoeff
  have hpH : Head p (d+1) 1 := by
    exact ⟨hd.le,by rw [←hd,←leadingCoeff,hp.leadingCoeff]⟩
  have hqH : Head q d B := ⟨le_rfl,rfl⟩
  have hx2 : Head (X^2 : Polynomial K) 2 1 := by
    rw [pow_two]
    simpa using (head_X (K:=K)).mul head_X
  have ht1 : Head (X^2*p^2) (2*d+4) 1 := by
    rw [pow_two]
    convert hx2.mul (hpH.mul hpH) using 1 <;> ring
  have hxq : Head (X*q) (d+1) B := by
    convert head_X.mul hqH using 1 <;> ring
  have hxqp := hxq.add hpH
  have ht2 : Head (C E.b₄*X*p*q) (2*d+2) (E.b₄*B) := by
    convert (((head_C E.b₄).mul head_X).mul hpH).mul hqH using 1 <;> ring
  have ht3 : Head (C E.b₆*(X*q+p)*q) (2*d+1)
      (E.b₆*(B+1)*B) := by
    convert ((head_C E.b₆).mul hxqp).mul hqH using 1 <;> ring
  have ht4 : Head (C E.b₈*q^2) (2*d) (E.b₈*B*B) := by
    rw [pow_two]
    convert (head_C E.b₈).mul (hqH.mul hqH) using 1 <;> ring
  have ht : Head (kumT E p q) (2*d+4) 1 := by
    unfold kumT
    simpa only [sub_zero] using (((ht1.sub (ht2.raise (by omega : 2*d+2<2*d+4))).sub
        (ht3.raise (by omega : 2*d+1<2*d+4))).sub (ht4.raise (by omega : 2*d<2*d+4)))
  exact ht.lc one_ne_zero

theorem kumD_scale (t : K) (p q : K[X]) :
    kumD (C t*p) (C t*q)=C (t^2)*kumD p q := by
  unfold kumD
  rw [map_pow]
  ring

theorem kumS_scale (E : WeierstrassCurve K) (t : K) (p q : K[X]) :
    kumS E (C t*p) (C t*q)=C (t^2)*kumS E p q := by
  unfold kumS
  rw [map_pow]
  ring

theorem kumT_scale (E : WeierstrassCurve K) (t : K) (p q : K[X]) :
    kumT E (C t*p) (C t*q)=C (t^2)*kumT E p q := by
  unfold kumT
  rw [map_pow]
  ring

/-- The Kummer addition law is now exactly a polynomial identity, not a
projective identity: all scale ambiguity is removed by monic numerators. -/
theorem normalized_kummer (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    kumT E (normP E (k+1)) (normQ E (k+1))=normP E k*normP E (k+2) ∧
    kumS E (normP E (k+1)) (normQ E (k+1))=
      normP E k*normQ E (k+2)+normQ E k*normP E (k+2) ∧
    kumD (normP E (k+1)) (normQ E (k+1))=normQ E k*normQ E (k+2) := by
  let a := coord E k
  let b := coord E (k+1)
  let c := coord E (k+2)
  have h := cross_kummer E k
  change (a.num*c.num)*KummerD b=KummerT E b*(a.denom*c.denom) ∧
    (a.num*c.denom+a.denom*c.num)*KummerD b=KummerS E b*(a.denom*c.denom) at h
  obtain ⟨t,ht,hT,hS,hD⟩ := scalar_primitive_triples (a.num*c.num)
    (a.num*c.denom+a.denom*c.num) (a.denom*c.denom)
    (KummerT E b) (KummerS E b) (KummerD b)
    (mul_ne_zero a.denom_ne_zero c.denom_ne_zero)
    (pow_ne_zero _ (coord_den_ne_num E (k+1) (by omega)))
    (primitive_pair a c) (primitive_kummer E b) h.1 h.2
  let A : K := ((k+1:ℕ):K)^2
  let B : K := ((k+2:ℕ):K)^2
  let Z : K := ((k+3:ℕ):K)^2
  have hA : A≠0 := pow_ne_zero _ (by exact_mod_cast (by omega : k+1≠0))
  have hZ : Z≠0 := pow_ne_zero _ (by exact_mod_cast (by omega : k+3≠0))
  have hTa : kumT E (normP E (k+1)) (normQ E (k+1)) =
      C (B^2*t)*(a.num*c.num) := by
    change kumT E (C B*b.num) (C B*b.denom)=_
    rw [kumT_scale]
    change C (B^2)*KummerT E b=_
    rw [hT,map_mul,mul_assoc]
  have hPa : normP E k*normP E (k+2)=C (A*Z)*(a.num*c.num) := by
    change (C A*a.num)*(C Z*c.num)=_
    rw [map_mul]
    ring
  have hnorm : (kumT E (normP E (k+1)) (normQ E (k+1))).Monic :=
    kumT_monic E _ _ (normP_monic E _) (by have h₁ := normP_deg E (k+1); have h₂ := normQ_deg E (k+1); omega)
  have hmonic := (normP_monic E k).mul (normP_monic E (k+2))
  have hscalar : B^2*t=A*Z := by
    have h1 := hnorm.leadingCoeff
    have h2 := hmonic.leadingCoeff
    rw [hTa,leadingCoeff_mul,leadingCoeff_C] at h1
    rw [hPa,leadingCoeff_mul,leadingCoeff_C] at h2
    apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr (mul_ne_zero (num_ne_zero E k) (num_ne_zero E (k+2))))
    exact h1.trans h2.symm
  refine ⟨by rw [hTa,hPa,hscalar],?_,?_⟩
  · change kumS E (C B*b.num) (C B*b.denom) =
      (C A*a.num)*(C Z*c.denom)+(C A*a.denom)*(C Z*c.num)
    rw [kumS_scale]
    change C (B^2)*KummerS E b=_
    rw [hS,←mul_assoc,←map_mul,hscalar,map_mul]
    ring
  · change kumD (C B*b.num) (C B*b.denom) =
      (C A*a.denom)*(C Z*c.denom)
    rw [kumD_scale]
    change C (B^2)*KummerD b=_
    rw [hD,←mul_assoc,←map_mul,hscalar,map_mul]
    ring

theorem norm_one (E : WeierstrassCurve K) [E.IsElliptic] :
    normP E 0=X ∧ normQ E 0=1 := by
  have hr : coord E 0=algebraMap K[X] (RatFunc K) X := by
    change algebraMap K[X] (RatFunc K) X / algebraMap K[X] (RatFunc K) 1=_
    simp
  simp [normP,normQ,hr]

theorem norm_two (E : WeierstrassCurve K) [E.IsElliptic] :
    normP E 1=E.Φ 2 ∧ normQ E 1=E.ΨSq 2 := by
  let r := coord E 1
  let p := E.Φ 2
  let q := E.ΨSq 2
  have hq : q≠0 := E.ΨSq_ne_zero (by norm_num : ((2:ℤ):K)≠0)
  have hcross : r.num*q=p*r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hprim : ∀ z : K, q.eval z=0 → p.eval z=0 → (0 : K[X]).eval z≠0 := by
    intro z hd hn
    obtain ⟨w,hw⟩ := ATK.BSDEllipticTwoDivisible.exists_affine_point E z
    have hD : ATK.BSDEllipticTwoDivisible.doubleDen E z=0 := by
      simpa [q,E.ΨSq_two,Ψ₂Sq,ATK.BSDEllipticTwoDivisible.doubleDen] using hd
    have hN : ATK.BSDEllipticTwoDivisible.doubleNum E z=0 := by
      simpa [p,E.Φ_two,ATK.BSDEllipticTwoDivisible.doubleNum] using hn
    exact (ATK.BSDEllipticTwoDivisible.double_denominator_not_common_zero hw hD hN).elim
  obtain ⟨t,ht,hT,hS,hD⟩ := scalar_primitive_triples r.num 0 r.denom p 0 q
    r.denom_ne_zero hq (fun z h0 hp => (reduced_eval_num_ne_of_denom_zero r z h0 hp).elim)
    hprim hcross (by simp)
  have htlc := congrArg leadingCoeff hD
  rw [leadingCoeff_mul,leadingCoeff_C,(RatFunc.monic_denom _).leadingCoeff,mul_one] at htlc
  change (E.ΨSq 2).leadingCoeff=t at htlc
  rw [E.leadingCoeff_ΨSq (by norm_num : ((2:ℤ):K)≠0)] at htlc
  have ht4 : t=(2:K)^2 := by simpa using htlc.symm
  subst t
  change C (((1+1:ℕ):K)^2)*r.num=p ∧ C (((1+1:ℕ):K)^2)*r.denom=q
  exact ⟨by simpa using hT.symm,by simpa using hD.symm⟩

section Ring
variable {R : Type*} [CommRing R]

/-- Integral recurrence using monic division only. No field fractions,
valuation-dependent choices, or inverse of the multiplier occur. -/
noncomputable def integralPair (E : WeierstrassCurve R) : ℕ → Polynomial R × Polynomial R
  | 0 => (X,1)
  | 1 => (E.Φ 2,E.ΨSq 2)
  | k+2 =>
    let a := integralPair E k
    let b := integralPair E (k+1)
    let P := kumT E b.1 b.2 /ₘ a.1
    let Q := (kumS E b.1 b.2-a.2*P) /ₘ a.1
    (P,Q)

theorem map_kumT (f : R →+* K) (E : WeierstrassCurve R) (p q : R[X]) :
    (kumT E p q).map f=kumT (E.map f) (p.map f) (q.map f) := by
  simp [kumT,WeierstrassCurve.map_b₄,WeierstrassCurve.map_b₆,WeierstrassCurve.map_b₈]
theorem map_kumS (f : R →+* K) (E : WeierstrassCurve R) (p q : R[X]) :
    (kumS E p q).map f=kumS (E.map f) (p.map f) (q.map f) := by
  simp [kumS,WeierstrassCurve.map_b₂,WeierstrassCurve.map_b₄,WeierstrassCurve.map_b₆]

/-- A fraction-field (or arbitrary injective field) realization of every
integral pair is *exactly* the actual normalized multiplication coordinate. -/
theorem integralPair_map (f : R →+* K) (hf : Function.Injective f)
    (E : WeierstrassCurve R) [(E.map f).IsElliptic] :
    ∀ k : ℕ, ((integralPair E k).1.map f=normP (E.map f) k) ∧
      ((integralPair E k).2.map f=normQ (E.map f) k)
  | 0 => by
    simp only [integralPair,map_X,Polynomial.map_one]
    exact ⟨(norm_one _).1.symm,(norm_one _).2.symm⟩
  | 1 => by
    simp only [integralPair,←WeierstrassCurve.map_Φ,←WeierstrassCurve.map_ΨSq]
    exact ⟨(norm_two _).1.symm,(norm_two _).2.symm⟩
  | k+2 => by
    let a := integralPair E k
    let b := integralPair E (k+1)
    have ha := integralPair_map f hf E k
    have hb := integralPair_map f hf E (k+1)
    change a.1.map f=normP (E.map f) k ∧ a.2.map f=normQ (E.map f) k at ha
    change b.1.map f=normP (E.map f) (k+1) ∧ b.2.map f=normQ (E.map f) (k+1) at hb
    have hm : a.1.Monic := (hf.monic_map_iff).mpr (by rw [ha.1]; exact normP_monic _ _)
    let P := kumT E b.1 b.2 /ₘ a.1
    change P.map f=normP (E.map f) (k+2) ∧
      ((kumS E b.1 b.2-a.2*P) /ₘ a.1).map f=normQ (E.map f) (k+2)
    have h := normalized_kummer (E.map f) k
    have hP : P.map f=normP (E.map f) (k+2) := by
      dsimp [P]
      rw [map_divByMonic f hm,map_kumT,ha.1,hb.1,hb.2,h.1,
        mul_divByMonic_cancel_left _ (normP_monic _ _)]
    refine ⟨hP,?_⟩
    rw [map_divByMonic f hm,Polynomial.map_sub,Polynomial.map_mul,map_kumS,
      ha.1,ha.2,hb.1,hb.2,hP,h.2.1,add_sub_cancel_right,
      mul_divByMonic_cancel_left _ (normP_monic _ _)]

theorem integralPair_monic (f : R →+* K) (hf : Function.Injective f)
    (E : WeierstrassCurve R) [(E.map f).IsElliptic] (k : ℕ) :
    (integralPair E k).1.Monic := (hf.monic_map_iff).mpr
      (by rw [(integralPair_map f hf E k).1]; exact normP_monic _ _)

theorem integralPair_Q_lc (f : R →+* K) (hf : Function.Injective f)
    (E : WeierstrassCurve R) [(E.map f).IsElliptic] (k : ℕ) :
    (integralPair E k).2.leadingCoeff=((k+1:ℕ):R)^2 := by
  apply hf
  rw [←leadingCoeff_map_of_injective hf,(integralPair_map f hf E k).2,normQ_lc]
  simp

end Ring

set_option pp.fullNames true
#print axioms scalar_primitive_triples
#print axioms normP_monic
#print axioms normQ_lc
#print axioms normalized_kummer
#print axioms norm_one
#print axioms norm_two
#print axioms integralPair_map
#print axioms integralPair_monic
#print axioms integralPair_Q_lc
end ATK.BSDEllipticIntegralCoordinates
