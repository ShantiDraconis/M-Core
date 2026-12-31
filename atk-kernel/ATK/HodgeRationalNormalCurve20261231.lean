import ATK.HodgeLinearProjective20261230
import ATK.HodgeProjectiveRay20261230

open MvPolynomial Topology AlgebraicGeometry CategoryTheory
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeLinearProjective20261230
open ATK.HodgeProjectiveRay20261230
open ATK.HodgeComponentsZero20261230 ATK.HodgeDegreeZeroClassMap20261230
open ATK.HodgeComponentsZeroResidual20261230 ATK.HodgeOfficialCycleLinear
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ATK.HodgeRationalNormalCurve20261231
noncomputable section
set_option linter.all false

variable (N : ℕ)

def binomial (i j k l : Fin (N+1)) : MvPolynomial (Fin (N+1)) ℂ :=
  X i * X j - X k * X l

def curveIdeal : Ideal (MvPolynomial (Fin (N+1)) ℂ) :=
  Ideal.span {p | ∃ i j k l : Fin (N+1), i.val + j.val = k.val + l.val ∧
    p = binomial N i j k l}

def Relations (v : V N) : Prop :=
  ∀ i j k l : Fin (N+1), i.val+j.val = k.val+l.val →
    v i * v j = v k * v l

theorem binomial_homogeneous (i j k l : Fin (N+1)) :
    (binomial N i j k l).IsHomogeneous 2 :=
  ((isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ j)).sub
    ((isHomogeneous_X ℂ k).mul (isHomogeneous_X ℂ l))

theorem curveIdeal_homogeneous :
    (curveIdeal N).IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ) := by
  unfold curveIdeal
  apply Ideal.homogeneous_span
  rintro p ⟨i,j,k,l,h,rfl⟩
  exact ⟨2,binomial_homogeneous N i j k l⟩

theorem mk_mem_curve_iff (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Zeros (curveIdeal N) ↔ Relations N v := by
  rw [mem_zeros_mk]
  constructor
  · intro h i j k l hij
    have q := h _ (Ideal.subset_span ⟨i,j,k,l,hij,rfl⟩) 2
      (binomial_homogeneous N i j k l)
    simpa [binomial,sub_eq_zero] using q
  · intro h
    have hk : curveIdeal N ≤ RingHom.ker (eval v) := by
      rw [curveIdeal,Ideal.span_le]
      rintro p ⟨i,j,k,l,hij,rfl⟩
      change binomial N i j k l ∈ RingHom.ker (eval v)
      rw [RingHom.mem_ker]
      simpa [binomial,sub_eq_zero] using h i j k l hij
    intro f hf d hd
    exact RingHom.mem_ker.mp (hk hf)

def veronese (a b : ℂ) : V N :=
  fun i => a^(N-i.val)*b^i.val

theorem veronese_relations (a b : ℂ) : Relations N (veronese N a b) := by
  intro i j k l hij
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hl := l.isLt
  have hsub : N-i.val+(N-j.val)=N-k.val+(N-l.val) := by omega
  simp only [veronese]
  calc
    a^(N-i.val)*b^i.val*(a^(N-j.val)*b^j.val) =
        a^(N-i.val+(N-j.val))*b^(i.val+j.val) := by
      rw [pow_add,pow_add]; ring
    _ = a^(N-k.val+(N-l.val))*b^(k.val+l.val) := by rw [hsub,hij]
    _ = a^(N-k.val)*b^k.val*(a^(N-l.val)*b^l.val) := by
      rw [pow_add,pow_add]; ring

theorem veronese_ne_zero (a b : ℂ) (hn : a ≠ 0 ∨ b ≠ 0) :
    veronese N a b ≠ 0 := by
  intro hh
  rcases hn with ha|hb
  · have h := congrFun hh (0 : Fin (N+1))
    simpa [veronese,ha] using h
  · have h := congrFun hh (Fin.last N)
    simpa [veronese,hb] using h

theorem relations_factor (hp : 0 < N) (v : V N) (hv : v ≠ 0)
    (h : Relations N v) : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ veronese N a b = v := by
  -- exact vector factorization; both the affine chart and its infinite endpoint
  by_cases hz : v 0 = 0
  · have hall : ∀ j : ℕ, ∀ hj : j < N, v ⟨j,by omega⟩ = 0 := by
      intro j
      induction j with
      | zero => intro hj; simpa using hz
      | succ j ih =>
        intro hj
        have hq := h ⟨j+1,by omega⟩ ⟨j+1,by omega⟩
          ⟨j,by omega⟩ ⟨j+2,by omega⟩ (by simp; omega)
        rw [ih (by omega),zero_mul] at hq
        exact (mul_eq_zero.mp hq).elim id id
    have hlast : v (Fin.last N) ≠ 0 := by
      intro he
      apply hv
      funext i
      by_cases hi : i.val < N
      · exact hall i.val hi
      · have heq : i = Fin.last N := Fin.ext (by simp; omega)
        simpa [heq] using he
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (v (Fin.last N)) hp
    have hbne : b ≠ 0 := by
      intro hz'; apply hlast; rw [← hb,hz',zero_pow (by omega)]
    refine ⟨0,b,Or.inr hbne,?_⟩
    funext i
    by_cases hi : i.val < N
    · rw [veronese,zero_pow (by omega),zero_mul,hall i.val hi]
    · have heq : i = Fin.last N := Fin.ext (by simp; omega)
      subst i
      simpa [veronese] using hb
  · obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (v 0) hp
    have hane : a ≠ 0 := by
      intro hz'; apply hz; rw [← ha,hz',zero_pow (by omega)]
    let t := v ⟨1,by omega⟩ / v 0
    have ht : v 0 * t = v ⟨1,by omega⟩ := by
      dsimp [t]
      field_simp
    have hrec : ∀ k : ℕ, ∀ hk : k < N+1, v ⟨k,hk⟩ = v 0 * t^k := by
      intro k
      induction k with
      | zero => intro hk; simp
      | succ k ih =>
        intro hk
        have heq := h 0 ⟨k+1,hk⟩ ⟨1,by omega⟩ ⟨k,by omega⟩ (by simp; omega)
        have hh := ih (by omega)
        rw [hh,←ht] at heq
        apply mul_left_cancel₀ hz
        rw [heq,pow_succ]
        ring
    refine ⟨a,a*t,Or.inl hane,?_⟩
    funext i
    rw [veronese,mul_pow,←mul_assoc,←pow_add,
      show N-i.val+i.val=N by omega,ha,hrec i.val i.isLt]


/-- For every degree at least two this is not a linear projective sector:
two exact endpoint vectors satisfy the defining equations, but their sum does not. -/
theorem curve_not_linear (hN : 2 ≤ N) :
    ∃ v w : V N, Relations N v ∧ Relations N w ∧ ¬ Relations N (v+w) := by
  refine ⟨veronese N 1 0,veronese N 0 1,
    veronese_relations N _ _,veronese_relations N _ _,?_⟩
  intro h
  have he := h 0 (Fin.last N) ⟨1,by omega⟩ ⟨N-1,by omega⟩ (by simp; omega)
  simp [veronese,zero_pow (by omega : N ≠ 0),
    zero_pow (by omega : N-1 ≠ 0),zero_pow (by omega : N-(N-1) ≠ 0)] at he

theorem pathConnected_curve (hp : 0 < N) : PathConnectedSpace (Zeros (curveIdeal N)) := by
  let _ : PathConnectedSpace {v : ℂ × ℂ // v ≠ 0} := punctured_complex_pathConnected
  let hn (v : {v : ℂ × ℂ // v ≠ 0}) : v.1.1 ≠ 0 ∨ v.1.2 ≠ 0 := by
    by_contra! h
    exact v.2 (Prod.ext h.1 h.2)
  let g : {v : ℂ × ℂ // v ≠ 0} → Zeros (curveIdeal N) := fun v =>
    ⟨Projectivization.mk ℂ (veronese N v.1.1 v.1.2) (veronese_ne_zero N _ _ (hn v)),
      (mk_mem_curve_iff N _ _).mpr (veronese_relations N _ _)⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply (continuous_mk' N).comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_fst.comp continuous_subtype_val).pow _).mul
      ((continuous_snd.comp continuous_subtype_val).pow _)
  have hs : Function.Surjective g := by
    intro p
    let v := p.1.rep
    have hv : v ≠ 0 := p.1.rep_nonzero
    have he : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
    have hr := (mk_mem_curve_iff N v hv).mp (he.symm ▸ p.2)
    obtain ⟨a,b,hab,h⟩ := relations_factor N hp v hv hr
    have hpab : (a,b) ≠ (0 : ℂ × ℂ) := by
      intro hh
      exact hab.elim (fun ha => ha (congrArg Prod.fst hh)) (fun hb => hb (congrArg Prod.snd hh))
    refine ⟨⟨(a,b),hpab⟩,Subtype.ext ?_⟩
    change Projectivization.mk ℂ (veronese N a b) _ = p.1
    simp only [h]
    exact he
  exact hs.pathConnectedSpace hg

theorem embedded_curve_pathConnected (hp : 0 < N) (W : VariedadeProjetivaLisa)
    (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i]
    (h : Set.range i = ProjectiveSpectrum.zeroLocus
      (homogeneousSubmodule (Fin (N+1)) ℂ) (curveIdeal N)) :
    PathConnectedSpace (Zeros (embeddingIdeal W N i).toIdeal) := by
  change Set.range (fun x : W.X => (show ProjectiveSpectrum
      (homogeneousSubmodule (Fin (N+1)) ℂ) from i x)) = _ at h
  have heq : Zeros (embeddingIdeal W N i).toIdeal = Zeros (curveIdeal N) :=
    (embeddedRay_preimage W N i).symm.trans
      ((congrArg (Set.preimage (analyticToSpectrum (N := N))) h).trans
        (analyticToSpectrum_zeroLocus _ (curveIdeal_homogeneous N)))
  rw [heq]
  exact pathConnected_curve N hp

#print axioms binomial_homogeneous
#print axioms curveIdeal_homogeneous
#print axioms mk_mem_curve_iff
#print axioms veronese_relations
#print axioms veronese_ne_zero
#print axioms relations_factor
#print axioms curve_not_linear
#print axioms pathConnected_curve
#print axioms embedded_curve_pathConnected
end
end ATK.HodgeRationalNormalCurve20261231
