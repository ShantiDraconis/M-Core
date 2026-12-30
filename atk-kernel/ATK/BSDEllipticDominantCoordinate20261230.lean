import ATK.BSDEllipticUniversalDivision20261230
open Field Classical Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace ATK.BSDEllipticDominantCoordinate
open ATK.BSDEllipticGenericX
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Exact coefficient at a declared degree, with all higher coefficients vanishing.
A zero coefficient is permitted, so cancellation never silently changes degree. -/
def Head (p : Polynomial K) (d : ℕ) (c : K) : Prop :=
  p.natDegree ≤ d ∧ p.coeff d = c

theorem Head.mul {p q : Polynomial K} {d e : ℕ} {c f : K}
    (hp : Head p d c) (hq : Head q e f) : Head (p*q) (d+e) (c*f) := by
  exact ⟨natDegree_mul_le_of_le hp.1 hq.1, by
    rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1,hp.2,hq.2]⟩

theorem Head.add {p q : Polynomial K} {d : ℕ} {c f : K}
    (hp : Head p d c) (hq : Head q d f) : Head (p+q) d (c+f) := by
  exact ⟨natDegree_add_le_of_degree_le hp.1 hq.1,by rw [coeff_add,hp.2,hq.2]⟩

theorem Head.sub {p q : Polynomial K} {d : ℕ} {c f : K}
    (hp : Head p d c) (hq : Head q d f) : Head (p-q) d (c-f) := by
  constructor
  · rw [sub_eq_add_neg]
    apply natDegree_add_le_of_degree_le hp.1
    simpa using hq.1
  · rw [coeff_sub,hp.2,hq.2]

theorem Head.raise {p : Polynomial K} {d e : ℕ} {c : K}
    (hp : Head p d c) (h : d<e) : Head p e 0 := by
  exact ⟨hp.1.trans h.le,coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt h)⟩

theorem Head.degree {p : Polynomial K} {d : ℕ} {c : K}
    (hp : Head p d c) (hc : c≠0) : p.natDegree=d :=
  natDegree_eq_of_le_of_coeff_ne_zero hp.1 (by rwa [hp.2])

theorem Head.lc {p : Polynomial K} {d : ℕ} {c : K}
    (hp : Head p d c) (hc : c≠0) : p.leadingCoeff=c := by
  rw [leadingCoeff,hp.degree hc,hp.2]

theorem head_C (c : K) : Head (C c) 0 c := by simp [Head]
theorem head_X : Head (X : Polynomial K) 1 1 := by simp [Head]

def Dominant (E : WeierstrassCurve K) (n : ℕ) (g : GenericX E n) : Prop :=
  g.p.natDegree = g.q.natDegree+1 ∧
  g.p.leadingCoeff = g.q.leadingCoeff/(n:K)^2

theorem generic_one_dominant (E : WeierstrassCurve K) :
    Dominant E 1 (generic_one E) := by simp [Dominant,generic_one]

theorem generic_two_dominant (E : WeierstrassCurve K) :
    Dominant E 2 (generic_two E) := by
  change (E.Φ (2:ℤ)).natDegree=(E.ΨSq (2:ℤ)).natDegree+1 ∧
    (E.Φ (2:ℤ)).leadingCoeff=(E.ΨSq (2:ℤ)).leadingCoeff/(2:K)^2
  rw [E.natDegree_Φ,E.natDegree_ΨSq (by norm_num : ((2:ℤ):K)≠0),
    E.leadingCoeff_Φ,E.leadingCoeff_ΨSq (by norm_num : ((2:ℤ):K)≠0)]
  norm_num

/-- Arithmetic driving the exact leading term; no value for a curve coefficient
is stipulated. The index m is arbitrary, including all prime indices. -/
theorem leading_step_scalar (m : ℕ) (hm : 1≤m) :
    2*((((m+1:ℕ):K)^2)⁻¹)*(1+((((m+1:ℕ):K)^2)⁻¹)) /
      (1-((((m+1:ℕ):K)^2)⁻¹))^2 - (((m:K)^2)⁻¹)
        = ((((m+2:ℕ):K)^2)⁻¹) := by
  have hm0 : (m:K)≠0 := by exact_mod_cast (by omega : m≠0)
  have h1 : ((m+1:ℕ):K)≠0 := by exact_mod_cast (by omega : m+1≠0)
  have h2 : ((m+2:ℕ):K)≠0 := by exact_mod_cast (by omega : m+2≠0)
  have hneq : ((m+1:ℕ):K)^2≠1 := by
    exact_mod_cast (by nlinarith : (m+1)^2≠1)
  have h3 : 1-((((m+1:ℕ):K)^2)⁻¹)≠0 := by
    intro he
    apply hneq
    field_simp [h1] at he
    linear_combination he
  push_cast at *
  field_simp [hm0,h1,h2,h3]
  <;> ring

theorem generic_step_dominant (E : WeierstrassCurve K) [E.IsElliptic]
    (m : ℕ) (hm : 1≤m) (a : GenericX E m) (b : GenericX E (m+1))
    (ha : Dominant E m a) (hb : Dominant E (m+1) b) :
    Dominant E (m+2) (generic_step E m hm a b) := by
  let d := b.q.natDegree
  let e := a.q.natDegree
  let A := a.q.leadingCoeff
  let B := b.q.leadingCoeff
  let u : K := (((m:K)^2)⁻¹)
  let v : K := ((((m+1:ℕ):K)^2)⁻¹)
  let w : K := ((((m+2:ℕ):K)^2)⁻¹)
  have hA : A≠0 := leadingCoeff_ne_zero.mpr a.q_ne
  have hB : B≠0 := leadingCoeff_ne_zero.mpr b.q_ne
  have hm0 : (m:K)≠0 := by exact_mod_cast (by omega : m≠0)
  have h1 : ((m+1:ℕ):K)≠0 := by exact_mod_cast (by omega : m+1≠0)
  have h2 : ((m+2:ℕ):K)≠0 := by exact_mod_cast (by omega : m+2≠0)
  have hv : 1-v≠0 := by
    have hneq : ((m+1:ℕ):K)^2≠1 := by
      exact_mod_cast (by nlinarith : (m+1)^2≠1)
    intro he
    apply hneq
    dsimp [v] at he
    field_simp [h1] at he
    linear_combination he
  have hw : w≠0 := inv_ne_zero (pow_ne_zero _ h2)
  have haQ : Head a.q e A := ⟨le_rfl,rfl⟩
  have hbQ : Head b.q d B := ⟨le_rfl,rfl⟩
  have haP : Head a.p (e+1) (A*u) := by
    unfold Head
    constructor
    · exact ha.1.le
    · rw [← ha.1,←leadingCoeff,ha.2]
      simp [A,u,div_eq_mul_inv]
  have hbP : Head b.p (d+1) (B*v) := by
    unfold Head
    constructor
    · exact hb.1.le
    · rw [← hb.1,←leadingCoeff,hb.2]
      simp [B,v,div_eq_mul_inv]
  have hxq : Head (X*b.q) (d+1) B := by
    convert head_X.mul hbQ using 1 <;> simp [Nat.add_comm]
  have hd0 : Head (X*b.q-b.p) (d+1) (B*(1-v)) := by
    convert hxq.sub hbP using 1
    <;> ring
  let D := (X*b.q-b.p)^2
  have hd : Head D (2*d+2) (B^2*(1-v)^2) := by
    unfold D
    rw [pow_two]
    convert hd0.mul hd0 using 1 <;> ring
  have hxqp : Head (X*b.q+b.p) (d+1) (B*(1+v)) := by
    convert hxq.add hbP using 1
    <;> ring
  have hxp : Head (X*b.p) (d+2) (B*v) := by
    convert head_X.mul hbP using 1 <;> ring
  have htwo : Head (2 : Polynomial K) 0 2 := by
    simpa only [map_ofNat] using (head_C (2:K))
  have ht1 : Head (2*X*b.p*(X*b.q+b.p)) (2*d+3)
      (2*B^2*v*(1+v)) := by
    rw [mul_assoc (2 : Polynomial K) X b.p]
    convert (htwo.mul hxp).mul hxqp using 1 <;> ring
  have ht2small : Head (C E.b₂*X*b.p*b.q) (2*d+2) (E.b₂*B^2*v) := by
    rw [mul_assoc (C E.b₂) X b.p]
    convert ((head_C E.b₂).mul hxp).mul hbQ using 1 <;> ring
  have ht3small : Head (C E.b₄*(X*b.q+b.p)*b.q) (2*d+1)
      (E.b₄*B^2*(1+v)) := by
    convert ((head_C E.b₄).mul hxqp).mul hbQ using 1 <;> ring
  have ht4small : Head (C E.b₆*b.q^2) (2*d) (E.b₆*B^2) := by
    rw [pow_two]
    convert (head_C E.b₆).mul (hbQ.mul hbQ) using 1 <;> ring
  let S := 2*X*b.p*(X*b.q+b.p)+C E.b₂*X*b.p*b.q+
        C E.b₄*(X*b.q+b.p)*b.q+C E.b₆*b.q^2
  have hs : Head S (2*d+3) (2*B^2*v*(1+v)) := by
    unfold S
    simpa only [add_zero] using (((ht1.add (ht2small.raise (by omega : 2*d+2<2*d+3))).add
      (ht3small.raise (by omega : 2*d+1<2*d+3))).add (ht4small.raise (by omega : 2*d<2*d+3)))
  let Q := D*a.q
  let P := S*a.q-D*a.p
  let L := B^2*(1-v)^2*A
  have hL : L≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ hv)) hA
  have hQ : Head Q (2*d+2+e) L := hd.mul haQ
  have hSA : Head (S*a.q) (2*d+2+e+1) ((2*B^2*v*(1+v))*A) := by
    convert hs.mul haQ using 1 <;> ring
  have hDA : Head (D*a.p) (2*d+2+e+1) (B^2*(1-v)^2*(A*u)) := by
    convert hd.mul haP using 1 <;> ring
  have hscl : 2*v*(1+v)/(1-v)^2-u=w := leading_step_scalar (K:=K) m hm
  have hrelation : (2*B^2*v*(1+v))*A - B^2*(1-v)^2*(A*u)=L*w := by
    dsimp [L]
    field_simp [hv] at hscl
    linear_combination (B^2*A)*hscl
  have hP : Head P (2*d+2+e+1) (L*w) := by
    rw [←hrelation]
    exact hSA.sub hDA
  unfold Dominant
  change P.natDegree=Q.natDegree+1 ∧ P.leadingCoeff=Q.leadingCoeff/((m+2:ℕ):K)^2
  rw [hP.degree (mul_ne_zero hL hw),hQ.degree hL,hP.lc (mul_ne_zero hL hw),hQ.lc hL]
  exact ⟨rfl,by simp [w,div_eq_mul_inv]⟩

/-- The raw denominator degree is determined, including surplus factors.
It need not equal n²−1 before cancellation. -/
theorem generic_step_raw_denominator (E : WeierstrassCurve K) [E.IsElliptic]
    (m : ℕ) (hm : 1≤m) (a : GenericX E m) (b : GenericX E (m+1))
    (hb : Dominant E (m+1) b) :
    (generic_step E m hm a b).q.natDegree =
      2*b.q.natDegree+2+a.q.natDegree := by
  let d := b.q.natDegree
  let B := b.q.leadingCoeff
  let v : K := ((((m+1:ℕ):K)^2)⁻¹)
  have hB : B≠0 := leadingCoeff_ne_zero.mpr b.q_ne
  have h1 : ((m+1:ℕ):K)≠0 := by exact_mod_cast (by omega : m+1≠0)
  have hv : 1-v≠0 := by
    have hneq : ((m+1:ℕ):K)^2≠1 := by
      exact_mod_cast (by nlinarith : (m+1)^2≠1)
    intro he
    apply hneq
    dsimp [v] at he
    field_simp [h1] at he
    linear_combination he
  have hbQ : Head b.q d B := ⟨le_rfl,rfl⟩
  have hbP : Head b.p (d+1) (B*v) := by
    unfold Head
    constructor
    · exact hb.1.le
    · rw [←hb.1,←leadingCoeff,hb.2]
      simp [B,v,div_eq_mul_inv]
  have hxq : Head (X*b.q) (d+1) B := by
    convert head_X.mul hbQ using 1 <;> simp [Nat.add_comm]
  have hd : Head (X*b.q-b.p) (d+1) (B*(1-v)) := by
    convert hxq.sub hbP using 1 <;> ring
  have hD : X*b.q-b.p≠0 := by
    intro he
    have hh := hd.2
    rw [he,coeff_zero] at hh
    exact mul_ne_zero hB hv hh.symm
  change ((X*b.q-b.p)^2*a.q).natDegree = 2*d+2+a.q.natDegree
  rw [natDegree_mul (pow_ne_zero _ hD) a.q_ne,natDegree_pow,hd.degree (mul_ne_zero hB hv)]
  ring

theorem generic_all_dominant (E : WeierstrassCurve K) [E.IsElliptic] :
    ∀ k : ℕ, Dominant E (k+1) (generic_all E k)
  | 0 => generic_one_dominant E
  | 1 => generic_two_dominant E
  | k+2 => generic_step_dominant E (k+1) (by omega)
      (generic_all E k) (generic_all E (k+1))
      (generic_all_dominant E k) (generic_all_dominant E (k+1))

/-- Reduced rational coordinate has a simple pole at infinity for every n>0.
This is not the total rational-map degree; it retains the distinction between
leading exponent and the numerator and denominator degrees. -/
theorem generic_all_intDegree (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    let g := generic_all E k
    RatFunc.intDegree
      (algebraMap K[X] (RatFunc K) g.p / algebraMap K[X] (RatFunc K) g.q) = 1 := by
  dsimp only
  let g := generic_all E k
  have h := generic_all_dominant E k
  have hp : g.p≠0 := by
    apply ne_zero_of_natDegree_gt
    change 0<(generic_all E k).p.natDegree
    rw [h.1]
    omega
  rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp)
    (RatFunc.algebraMap_ne_zero g.q_ne),RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial]
  change ((g.p.natDegree:ℤ)-(g.q.natDegree:ℤ))=1
  have hd : g.p.natDegree=g.q.natDegree+1 := h.1
  omega

/-- Cancellation of common polynomial factors preserves the exact leading
coefficient ratio. The coefficient is 1/(k+1)^2, not a fitted asymptotic. -/
theorem generic_all_reduced_leading (E : WeierstrassCurve K) [E.IsElliptic] (k : ℕ) :
    let g := generic_all E k
    let r : RatFunc K := algebraMap K[X] (RatFunc K) g.p /
      algebraMap K[X] (RatFunc K) g.q
    r.num.leadingCoeff=r.denom.leadingCoeff/((k+1:ℕ):K)^2 := by
  dsimp only
  let g := generic_all E k
  let r : RatFunc K := algebraMap K[X] (RatFunc K) g.p /
      algebraMap K[X] (RatFunc K) g.q
  change r.num.leadingCoeff=r.denom.leadingCoeff/((k+1:ℕ):K)^2
  have h := generic_all_dominant E k
  have hc : r.num*g.q=g.p*r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff g.q_ne).mpr rfl
  have hlead := congrArg Polynomial.leadingCoeff hc
  simp only [leadingCoeff_mul] at hlead
  have hd : g.q.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr g.q_ne
  have hn : ((k+1:ℕ):K)≠0 := by exact_mod_cast (by omega : k+1≠0)
  have hh : g.p.leadingCoeff=g.q.leadingCoeff/((k+1:ℕ):K)^2 := h.2
  apply mul_right_cancel₀ hd
  rw [hlead,hh]
  ring

set_option pp.fullNames true
#print axioms generic_all_reduced_leading
#print axioms generic_all_intDegree
#print axioms Head.mul
#print axioms Head.add
#print axioms Head.sub
#print axioms Head.raise
#print axioms Head.degree
#print axioms Head.lc
#print axioms generic_one_dominant
#print axioms generic_two_dominant
#print axioms leading_step_scalar
#print axioms generic_step_dominant
#print axioms generic_step_raw_denominator
#print axioms generic_all_dominant
end ATK.BSDEllipticDominantCoordinate
