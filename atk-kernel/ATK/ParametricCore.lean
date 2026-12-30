import ATK.LURNI

/-! Universal parameter lift. Explicit IDs label occurrences, not independent
mathematical degrees of freedom. The classical problem is recovered only on
its original constraints. No terminal conjecture is assumed or asserted. -/
namespace ATK.ParametricCore

inductive Family where
  | riemann | beal | navierStokes | pnp | bsd | hodge | yangMills
  deriving DecidableEq, Repr

inductive ParamClass where
  | integer | rational | irrational | complexComponent | numerator | denominator
  | exponent | discreteIndex | dimension | lowerLimit | upperLimit | asymptoticScale
  | derivativeOrder | integralOrder | differentialCoefficient | function | operator
  | vector | tensor | metric | norm | measure | domain | initialCondition
  | boundaryCondition | symmetry | invariant | residual | tail | bound
  | multiplicity | cardinality | eigensystem | topology | equivalenceClass
  | structuredZero | orientedDivergence | witness | arithmeticRelation | domainTransform
  deriving DecidableEq, Repr

def count : Family → ℕ
  | .riemann => 30
  | .beal => 24
  | .navierStokes => 30
  | .pnp => 24
  | .bsd => 26
  | .hodge => 24
  | .yangMills => 28

structure ParameterId where
  family : Family
  slot : Fin (count family)

def ParameterId.number (k : ParameterId) : ℕ := k.slot.val + 1

theorem parameter_count :
    count .riemann + count .beal + count .navierStokes + count .pnp +
    count .bsd + count .hodge + count .yangMills = 186 := by decide

/-- No value is assigned by merely declaring an identifier; different slots
can have distinct types. Equality constraints can link actual occurrences. -/
def Assignment (V : ParameterId → Type u) := (k : ParameterId) → V k

structure ParameterRecord (X : Type u) where
  id : ParameterId
  kind : ParamClass
  value : X
  origin : String
  dependencies : List ParameterId

inductive RelationKind where
  | identity | equivalence | implication | analogy | hypothesis | refutation
  deriving DecidableEq, Repr

/-- A relation is certified by its actual proof, not by its metadata. -/
structure CertifiedRelation (X : Type u) (Y : Type v) (R : X → Y → Prop) where
  source : X
  target : Y
  proof : R source target

structure RatioPair (K : Type u) [Zero K] where
  numerator : K
  denominator : K
  denominator_ne : denominator ≠ 0

namespace RatioPair
variable {K : Type u} [Field K]

noncomputable def value (p : RatioPair K) : K := p.numerator / p.denominator

noncomputable def scale (p : RatioPair K) (l : K) (hl : l ≠ 0) : RatioPair K :=
  ⟨l*p.numerator, l*p.denominator, mul_ne_zero hl p.denominator_ne⟩

theorem value_scale (p : RatioPair K) (l : K) (hl : l ≠ 0) :
    (p.scale l hl).value = p.value := by
  unfold scale value
  dsimp
  field_simp [hl,p.denominator_ne]

noncomputable def lift (c b : K) (hb : b ≠ 0) : RatioPair K := ⟨c*b,b,hb⟩

theorem value_lift (c b : K) (hb : b ≠ 0) : (lift c b hb).value = c := by
  unfold lift value
  dsimp
  field_simp [hb]

noncomputable def add (p q : RatioPair K) : RatioPair K :=
  ⟨p.numerator*q.denominator+q.numerator*p.denominator,
   p.denominator*q.denominator, mul_ne_zero p.denominator_ne q.denominator_ne⟩

noncomputable def sub (p q : RatioPair K) : RatioPair K :=
  ⟨p.numerator*q.denominator-q.numerator*p.denominator,
   p.denominator*q.denominator, mul_ne_zero p.denominator_ne q.denominator_ne⟩

noncomputable def mul (p q : RatioPair K) : RatioPair K :=
  ⟨p.numerator*q.numerator, p.denominator*q.denominator,
   mul_ne_zero p.denominator_ne q.denominator_ne⟩

noncomputable def div (p q : RatioPair K) (hq : q.numerator ≠ 0) : RatioPair K :=
  ⟨p.numerator*q.denominator, p.denominator*q.numerator,
   mul_ne_zero p.denominator_ne hq⟩

noncomputable def pow (p : RatioPair K) (n : ℕ) : RatioPair K :=
  ⟨p.numerator^n, p.denominator^n, pow_ne_zero n p.denominator_ne⟩

theorem value_add (p q : RatioPair K) : (p.add q).value = p.value+q.value := by
  unfold add value
  dsimp
  field_simp [p.denominator_ne,q.denominator_ne] <;> ring

theorem value_sub (p q : RatioPair K) : (p.sub q).value = p.value-q.value := by
  unfold sub value
  dsimp
  field_simp [p.denominator_ne,q.denominator_ne] <;> ring

theorem value_mul (p q : RatioPair K) : (p.mul q).value = p.value*q.value := by
  unfold mul value
  dsimp
  field_simp [p.denominator_ne,q.denominator_ne] <;> ring

theorem value_div (p q : RatioPair K) (hq : q.numerator ≠ 0) :
    (p.div q hq).value = p.value/q.value := by
  unfold div value
  dsimp
  field_simp [p.denominator_ne,q.denominator_ne,hq] <;> ring

theorem value_pow (p : RatioPair K) (n : ℕ) : (p.pow n).value = p.value^n := by
  simp [pow,value,div_pow]

theorem value_eq_iff_cross (p q : RatioPair K) :
    p.value = q.value ↔ p.numerator*q.denominator = q.numerator*p.denominator := by
  unfold value
  exact div_eq_div_iff p.denominator_ne q.denominator_ne

/-- Exact scale classification: equality of ratios iff a common nonzero
scale links both operands. This is stronger than informal cancellation. -/
theorem value_eq_iff_scale (p q : RatioPair K) :
    p.value = q.value ↔ ∃ l : K, l ≠ 0 ∧
      q.numerator = l*p.numerator ∧ q.denominator = l*p.denominator := by
  constructor
  · intro h
    have hc := (value_eq_iff_cross p q).mp h
    refine ⟨q.denominator/p.denominator, div_ne_zero q.denominator_ne p.denominator_ne, ?_, ?_⟩
    · field_simp [p.denominator_ne]
      linear_combination -hc
    · field_simp [p.denominator_ne]
  · rintro ⟨l,hl,hn,hd⟩
    apply (value_eq_iff_cross p q).mpr
    rw [hn,hd]
    ring

theorem exact_residual (p : RatioPair K) (c : K) :
    p.value-c = (p.numerator-c*p.denominator)/p.denominator := by
  unfold value
  field_simp [p.denominator_ne] <;> ring

theorem zero_residual_iff (p : RatioPair K) (c : K) :
    p.value=c ↔ p.numerator=c*p.denominator := by
  unfold value
  exact div_eq_iff p.denominator_ne

end RatioPair

theorem relative_residual (p : RatioPair ℝ) (c e : ℝ)
    (h : |p.numerator-c*p.denominator| ≤ e*|p.denominator|) :
    |p.value-c| ≤ e := by
  rw [p.exact_residual c, abs_div]
  exact (div_le_iff₀ (abs_pos.mpr p.denominator_ne)).mpr h

theorem integer_exact_zero (r : ℤ) (h : |r| < 1) : r = 0 := by
  have hh := abs_lt.mp h
  omega

theorem integer_exact_nonzero (r : ℤ) (h : r ≠ 0) : 1 ≤ |r| := by
  by_contra! hh
  exact h (integer_exact_zero r hh)

/-- General invertible linear system: the inverse gives the unique value. -/
theorem linear_system_unique {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (M : E ≃ₗ[K] F) (x : E) (b : F) :
    M x=b ↔ x=M.symm b := by
  constructor
  · intro h
    apply M.injective
    simpa using h
  · intro h
    rw [h, M.apply_symm_apply]

/-- T05's local conclusion stated for an actual injective neighborhood.
The inverse function theorem supplies such a neighborhood for an
appropriate invertible derivative; this lemma does not assume a root. -/
theorem local_unique_of_injective {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) (x : X) (U : Set X) (hx : x ∈ U)
    (hinj : Set.InjOn f U) :
    ∀ y ∈ U, f y = f x → y=x :=
  fun y hy he => hinj hy hx he

theorem transport_zero {X Y K : Type*} [Zero K]
    (F : Y → K) (G : X → K) (phi : X → Y)
    (h : ∀ x, F (phi x)=G x) (x : X) :
    G x=0 ↔ F (phi x)=0 := by rw [h x]

/-- Exact recovery with both directions proved. A lifted solution outside
the original constraints is not evidence about the original problem. -/
theorem original_solution_set {X Y : Type*} (P : Y → Prop)
    (S C : Set X) (pi : X → Y)
    (sound : ∀ x, x ∈ S → x ∈ C → P (pi x))
    (complete : ∀ y, P y → ∃ x, x ∈ S ∧ x ∈ C ∧ pi x=y) :
    {y | P y} = pi '' (S ∩ C) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hs,hc,he⟩ := complete y hy
    exact ⟨x,⟨hs,hc⟩,he⟩
  · rintro ⟨x,⟨hs,hc⟩,rfl⟩
    exact sound x hs hc

/-- A bound on a signed/vector tail never discards the tail itself. -/
theorem tail_lower {E : Type*} [SeminormedAddCommGroup E]
    (full finite tail : E) (e : ℝ)
    (h : full=finite+tail) (ht : ‖tail‖ ≤ e) :
    ‖finite‖-e ≤ ‖full‖ := by
  have he : finite=full+(-tail) := by rw [h]; abel
  have hh := norm_add_le full (-tail)
  rw [← he,norm_neg] at hh
  linarith

theorem tail_excludes_zero {E : Type*} [SeminormedAddCommGroup E]
    (full finite tail : E) (e : ℝ)
    (h : full=finite+tail) (ht : ‖tail‖ ≤ e)
    (hm : 0 < ‖finite‖-e) : full ≠ 0 := by
  intro hz
  have hh := tail_lower full finite tail e h ht
  rw [hz,norm_zero] at hh
  linarith

open Filter Topology

/-- Variable common scale, including scales tending to zero or infinity.
Only eventual nonvanishing is needed, not a separate bound on the scale. -/
theorem common_scale_limit {I : Type*} {F : Filter I}
    (A B g a b : I → ℝ) (alpha beta : ℝ)
    (hA : ∀ᶠ i in F, A i=g i*a i) (hB : ∀ᶠ i in F, B i=g i*b i)
    (hg : ∀ᶠ i in F, g i≠0)
    (ha : Tendsto a F (𝓝 alpha)) (hb : Tendsto b F (𝓝 beta)) (hbeta : beta≠0) :
    Tendsto (fun i => A i/B i) F (𝓝 (alpha/beta)) := by
  have hQ := ha.div hb hbeta
  apply hQ.congr'
  filter_upwards [hA,hB,hg,hb.eventually_ne hbeta] with i hi hj hk hb'
  change a i / b i = A i / B i
  rw [hi,hj]
  field_simp [hk,hb']

/-- The quotient rule keeps numerator, denominator, and both derivatives. -/
theorem quotient_derivative (a b : ℝ → ℝ) (x da db : ℝ)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hn : b x ≠ 0) :
    HasDerivAt (fun t => a t / b t) ((da*b x-a x*db)/(b x)^2) x :=
  ha.div hb hn

/-- T04 with the actual determinant guard, without a supplied inverse. -/
theorem matrix_system_unique {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (M : Matrix n n K) (hd : M.det ≠ 0) (x b : n → K)
    (h : M.mulVec x = b) : x = M⁻¹.mulVec b := by
  calc
    x = (1 : Matrix n n K).mulVec x := by simp
    _ = (M⁻¹ * M).mulVec x := by rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hd)]
    _ = M⁻¹.mulVec (M.mulVec x) := (Matrix.mulVec_mulVec x _ _).symm
    _ = M⁻¹.mulVec b := by rw [h]

/-- T05: the inverse function theorem gives local uniqueness from an actual
invertible strict derivative (for C¹ finite-dimensional maps this is the
nonzero Jacobian condition). It does not assert existence of a zero. -/
theorem local_unique_of_invertible_derivative {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) (D : E ≃L[ℝ] F)
    (h : HasStrictFDerivAt f (D : E →L[ℝ] F) x) :
    ∀ᶠ y in 𝓝 x, f y=f x → y=x := by
  have hleft := h.eventually_left_inverse
  have hx := hleft.self_of_nhds
  filter_upwards [hleft] with y hy hxy
  calc
    y = HasStrictFDerivAt.localInverse f D x h (f y) := hy.symm
    _ = HasStrictFDerivAt.localInverse f D x h (f x) := by rw [hxy]
    _ = x := hx

theorem log_value (p : RatioPair ℝ) (ha : 0 < p.numerator) (hb : 0 < p.denominator) :
    Real.log p.value=Real.log p.numerator-Real.log p.denominator :=
  Real.log_div ha.ne' hb.ne'

theorem sqrt_value (p : RatioPair ℝ) (ha : 0 ≤ p.numerator) :
    Real.sqrt p.value=Real.sqrt p.numerator/Real.sqrt p.denominator :=
  Real.sqrt_div ha _

#print axioms matrix_system_unique
#print axioms local_unique_of_invertible_derivative
#print axioms log_value
#print axioms sqrt_value

/-- Separate scales remain visible; unlike common-scale cancellation,
this is an exact product of two independent ratios. -/
theorem independent_scales_exact (gA gB a b : ℝ) (hgB : gB≠0) (hb : b≠0) :
    (gA*a)/(gB*b)=(gA/gB)*(a/b) := by
  field_simp [hgB,hb]

theorem independent_scales_limit {I : Type*} {F : Filter I}
    (gA gB a b : I → ℝ) (l alpha beta : ℝ)
    (hg : ∀ᶠ i in F, gB i≠0)
    (hl : Tendsto (fun i => gA i/gB i) F (𝓝 l))
    (ha : Tendsto a F (𝓝 alpha)) (hb : Tendsto b F (𝓝 beta)) (hbeta : beta≠0) :
    Tendsto (fun i => (gA i*a i)/(gB i*b i)) F (𝓝 (l*(alpha/beta))) := by
  have h := hl.mul (ha.div hb hbeta)
  apply h.congr'
  filter_upwards [hg,hb.eventually_ne hbeta] with i hi hj
  change (gA i/gB i)*(a i/b i)=(gA i*a i)/(gB i*b i)
  exact (independent_scales_exact _ _ _ _ hi hj).symm

/-- Finite truncation stores its exact remainder; the proof is algebraic,
not an assertion that the series converges. -/
structure Expansion where
  coefficients : ℕ → ℝ
  cutoff : ℕ
  remainder : ℝ

noncomputable def Expansion.value (p : Expansion) (h : ℝ) : ℝ :=
  (∑ j ∈ Finset.range p.cutoff, p.coefficients j*h^j)+p.remainder

theorem expansion_ratio_exact (p q : Expansion) (h gA gB : ℝ)
    (hg : gB≠0) (hq : q.value h≠0) :
    (gA*p.value h)/(gB*q.value h) =
      (gA/gB) *
      (((∑ j ∈ Finset.range p.cutoff, p.coefficients j*h^j)+p.remainder) /
       ((∑ j ∈ Finset.range q.cutoff, q.coefficients j*h^j)+q.remainder)) := by
  simpa only [Expansion.value] using independent_scales_exact gA gB
    (p.value h) (q.value h) hg hq

#print axioms independent_scales_exact
#print axioms independent_scales_limit
#print axioms expansion_ratio_exact

/-- The extra independent linear relation determines BOTH operands.
The determinant is p*u+q*v. Without this nonzero condition the ratio
alone cannot determine their common scale. -/
theorem eliminate_ratio_with_linear {K : Type*} [Field K]
    (A B u v p q k : K)
    (hr : A*v=u*B) (hl : p*A+q*B=k)
    (hd : p*u+q*v≠0) :
    A=k*u/(p*u+q*v) ∧ B=k*v/(p*u+q*v) := by
  constructor
  · apply (eq_div_iff hd).2
    linear_combination q*hr + u*hl
  · apply (eq_div_iff hd).2
    linear_combination -p*hr + v*hl

/-- If the second equation is dependent, compatibility itself forces
the right-hand side to vanish; it cannot select a unique scale. -/
theorem dependent_linear_forces_zero {K : Type*} [Field K]
    (A B u v p q k : K) (hv : v≠0)
    (hr : A*v=u*B) (hl : p*A+q*B=k) (hd : p*u+q*v=0) :
    k=0 := by
  have he : k*v=0 := by linear_combination p*hr - v*hl + B*hd
  exact (mul_eq_zero.mp he).resolve_right hv

#print axioms eliminate_ratio_with_linear
#print axioms dependent_linear_forces_zero

#print axioms parameter_count
#print axioms RatioPair.value_scale
#print axioms RatioPair.value_lift
#print axioms RatioPair.value_add
#print axioms RatioPair.value_sub
#print axioms RatioPair.value_mul
#print axioms RatioPair.value_div
#print axioms RatioPair.value_pow
#print axioms RatioPair.value_eq_iff_cross
#print axioms RatioPair.value_eq_iff_scale
#print axioms RatioPair.exact_residual
#print axioms RatioPair.zero_residual_iff
#print axioms relative_residual
#print axioms integer_exact_zero
#print axioms integer_exact_nonzero
#print axioms linear_system_unique
#print axioms local_unique_of_injective
#print axioms transport_zero
#print axioms original_solution_set
#print axioms tail_lower
#print axioms tail_excludes_zero
#print axioms common_scale_limit
#print axioms quotient_derivative
end ATK.ParametricCore
