import ATK.MathlibBridge.HodgeAffine
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
Complex points of a presented affine scheme, in coordinates. The topology
is characterized by evaluation of all functions in the coordinate ring.
This is the affine step, not the gluing of schemes or the Hodge decomposition.
-/

namespace ATK.MathlibBridge.HodgeAffine
universe u
variable {ι : Type u}

abbrev CoordRing (S : Set (MvPolynomial ι ℂ)) :=
  MvPolynomial ι ℂ ⧸ Ideal.span S

noncomputable def toCharacter {S : Set (MvPolynomial ι ℂ)} (x : Points S) :
    CoordRing S →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (Ideal.span S) (MvPolynomial.aeval x.val) (by
    have h : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval x.val) :=
      Ideal.span_le.mpr fun p hp => RingHom.mem_ker.mpr (x.property p hp)
    intro p hp
    exact RingHom.mem_ker.mp (h hp))

@[simp] theorem toCharacter_mk {S : Set (MvPolynomial ι ℂ)} (x : Points S)
    (p : MvPolynomial ι ℂ) :
    toCharacter x (Ideal.Quotient.mkₐ ℂ (Ideal.span S) p) = MvPolynomial.eval x.val p :=
  rfl

private theorem eval_coords {S : Set (MvPolynomial ι ℂ)} (φ : CoordRing S →ₐ[ℂ] ℂ)
    (p : MvPolynomial ι ℂ) :
    MvPolynomial.eval (fun i => φ (Ideal.Quotient.mkₐ ℂ (Ideal.span S) (MvPolynomial.X i))) p =
      φ (Ideal.Quotient.mkₐ ℂ (Ideal.span S) p) := by
  have h : (MvPolynomial.aeval
      (fun i => φ (Ideal.Quotient.mkₐ ℂ (Ideal.span S) (MvPolynomial.X i))) :
      MvPolynomial ι ℂ →ₐ[ℂ] ℂ) = φ.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span S)) :=
    MvPolynomial.algHom_ext (fun i => by simp)
  exact congrArg (fun f : MvPolynomial ι ℂ →ₐ[ℂ] ℂ => f p) h

noncomputable def ofCharacter {S : Set (MvPolynomial ι ℂ)} (φ : CoordRing S →ₐ[ℂ] ℂ) :
    Points S :=
  ⟨fun i => φ (Ideal.Quotient.mkₐ ℂ (Ideal.span S) (MvPolynomial.X i)), by
    intro p hp
    rw [eval_coords]
    have hzero : Ideal.Quotient.mkₐ ℂ (Ideal.span S) p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
    rw [hzero, map_zero]⟩

/-- Coordinate zeros and complex algebra characters are exactly the same points. -/
noncomputable def pointsEquivCharacters (S : Set (MvPolynomial ι ℂ)) :
    Points S ≃ (CoordRing S →ₐ[ℂ] ℂ) where
  toFun := toCharacter
  invFun := ofCharacter
  left_inv x := by
    apply Subtype.ext
    funext i
    change toCharacter x (Ideal.Quotient.mkₐ ℂ (Ideal.span S) (MvPolynomial.X i)) = x.val i
    rw [toCharacter_mk, MvPolynomial.eval_X]
  right_inv φ := by
    ext a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span S) a
    rw [toCharacter_mk]
    exact eval_coords φ p

/-- Every function in the coordinate ring is continuous on the complex locus. -/
theorem continuous_characterEval {S : Set (MvPolynomial ι ℂ)} (a : CoordRing S) :
    Continuous (fun x : Points S => toCharacter x a) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span S) a
  simpa only [toCharacter_mk, Function.comp_def] using
    (MvPolynomial.continuous_eval p).comp (continuous_subtype_val :
      Continuous (Subtype.val : Points S → ι → ℂ))

/-- The affine topology is the initial topology for coordinate-ring evaluations,
stated as the universal criterion for continuity into the locus. -/
theorem continuous_iff_characterEval {S : Set (MvPolynomial ι ℂ)}
    {Z : Type*} [TopologicalSpace Z] (f : Z → Points S) :
    Continuous f ↔ ∀ a : CoordRing S, Continuous (fun z => toCharacter (f z) a) := by
  constructor
  · intro hf a
    exact (continuous_characterEval a).comp hf
  · intro h
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hi := h (Ideal.Quotient.mkₐ ℂ (Ideal.span S) (MvPolynomial.X i))
    simp only [toCharacter_mk, MvPolynomial.eval_X] at hi
    exact hi

/-- Changing the presentation by an algebra isomorphism preserves the topology. -/
noncomputable def homeomorphOfCoordEquiv {κ : Type*} {S : Set (MvPolynomial ι ℂ)}
    {T : Set (MvPolynomial κ ℂ)} (e : CoordRing S ≃ₐ[ℂ] CoordRing T) :
    Points S ≃ₜ Points T := by
  let E : (CoordRing S →ₐ[ℂ] ℂ) ≃ (CoordRing T →ₐ[ℂ] ℂ) :=
    { toFun := fun φ => φ.comp e.symm.toAlgHom
      invFun := fun ψ => ψ.comp e.toAlgHom
      left_inv := fun φ => by ext a; simp
      right_inv := fun ψ => by ext a; simp }
  let F := (pointsEquivCharacters S).trans (E.trans (pointsEquivCharacters T).symm)
  refine ⟨F, ?_, ?_⟩
  · apply (continuous_iff_characterEval F).mpr
    intro a
    change Continuous (fun x => (pointsEquivCharacters T)
      ((pointsEquivCharacters T).symm (E ((pointsEquivCharacters S) x))) a)
    simp only [Equiv.apply_symm_apply]
    change Continuous (fun x : Points S => toCharacter x (e.symm a))
    exact continuous_characterEval (e.symm a)
  · apply (continuous_iff_characterEval F.symm).mpr
    intro a
    change Continuous (fun x => (pointsEquivCharacters S)
      ((pointsEquivCharacters S).symm (E.symm ((pointsEquivCharacters T) x))) a)
    simp only [Equiv.apply_symm_apply]
    change Continuous (fun x : Points T => toCharacter x (e a))
    exact continuous_characterEval (e a)

end ATK.MathlibBridge.HodgeAffine

#print axioms ATK.MathlibBridge.HodgeAffine.pointsEquivCharacters
#print axioms ATK.MathlibBridge.HodgeAffine.continuous_iff_characterEval
#print axioms ATK.MathlibBridge.HodgeAffine.homeomorphOfCoordEquiv
