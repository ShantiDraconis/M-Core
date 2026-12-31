import ATK.HodgeLinearProjective20261230

open MvPolynomial Topology
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open ATK.HodgeComponentsZero20261230 ATK.HodgeDegreeZeroClassMap20261230
open ATK.HodgeComponentsZeroResidual20261230 ATK.HodgeLinearProjective20261230
open scoped BigOperators

set_option linter.all false

namespace ATK.HodgeHyperbolicQuadric20261231
noncomputable section
variable {N : ℕ} {I : Type} [Fintype I] [Nonempty I]
variable (e : Fin (N+1) ≃ Option (Option I))

def ix := e.symm none
def iy := e.symm (some none)
def iz (i : I) := e.symm (some (some i))

def quadricPolynomial : MvPolynomial (Fin (N+1)) ℂ :=
  X (ix e) * X (iy e) - ∑ i, X (iz e i) ^ 2

theorem quadricPolynomial_homogeneous : (quadricPolynomial e).IsHomogeneous 2 := by
  unfold quadricPolynomial
  refine ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub ?_
  refine IsHomogeneous.sum _ _ _ (fun i _ => ?_)
  simpa [pow_two] using (isHomogeneous_X ℂ (iz e i)).mul (isHomogeneous_X ℂ (iz e i))

def quadricIdeal : Ideal (MvPolynomial (Fin (N+1)) ℂ) :=
  Ideal.span {quadricPolynomial e}

def Q (z : I → ℂ) : ℂ := ∑ i, z i ^ 2

def B (z w : I → ℂ) : ℂ := ∑ i, z i * w i

theorem Q_add_smul (z w : I → ℂ) (t : ℂ) :
    Q (z + t • w) = Q z + 2*t*B z w + t^2 * Q w := by
  classical
  unfold Q B
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

def vec (x y : ℂ) (z : I → ℂ) : V N :=
  fun i => match e i with
    | none => x
    | some none => y
    | some (some j) => z j

@[simp] theorem vec_x (x y : ℂ) (z : I → ℂ) : vec e x y z (ix e) = x := by
  simp [vec,ix]
@[simp] theorem vec_y (x y : ℂ) (z : I → ℂ) : vec e x y z (iy e) = y := by
  simp [vec,iy]
@[simp] theorem vec_z (x y : ℂ) (z : I → ℂ) (i : I) : vec e x y z (iz e i) = z i := by
  simp [vec,iz]

theorem vec_eta (v : V N) : vec e (v (ix e)) (v (iy e)) (fun j => v (iz e j)) = v := by
  funext i
  unfold vec ix iy iz
  cases h : e i with
  | none => simpa [h] using congrArg v (e.symm_apply_apply i)
  | some t =>
    cases t with
    | none => simpa [h] using congrArg v (e.symm_apply_apply i)
    | some j => simpa [h] using congrArg v (e.symm_apply_apply i)

theorem continuous_vec {A : Type*} [TopologicalSpace A]
    {x y : A → ℂ} {z : A → I → ℂ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun a => vec e (x a) (y a) (z a)) := by
  apply continuous_pi
  intro i
  cases h : e i with
  | none => simpa [vec,h] using hx
  | some t =>
    cases t with
    | none => simpa [vec,h] using hy
    | some j => simpa [vec,h,Function.comp_def] using (continuous_apply j).comp hz

theorem continuous_Q : Continuous (Q : (I → ℂ) → ℂ) :=
  continuous_finset_sum _ (fun j _ => (continuous_apply j).pow 2)

abbrev Cone := {v : V N // v ≠ 0 ∧ v (ix e) * v (iy e) = Q (fun j => v (iz e j))}

theorem vec_mem (x y : ℂ) (z : I → ℂ) (h : x*y = Q z)
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    vec e x y z ≠ 0 ∧ vec e x y z (ix e) * vec e x y z (iy e) =
      Q (fun j => vec e x y z (iz e j)) := by
  constructor
  · intro he
    have hx := congrFun he (ix e)
    have hy := congrFun he (iy e)
    have hz : z = 0 := by
      funext j
      simpa using congrFun he (iz e j)
    simp at hx hy
    exact hn.elim (fun hn => hn hx) (fun hn => hn.elim (fun hn => hn hy) (fun hn => hn hz))
  · simpa using h

def chart (v : {x : ℂ // x ≠ 0} × (I → ℂ)) : Cone e :=
  ⟨vec e v.1.1 (Q v.2 / v.1.1) v.2,vec_mem e _ _ _
    (by field_simp [v.1.2]) (Or.inl v.1.2)⟩

theorem continuous_chart : Continuous (chart e) := by
  apply Continuous.subtype_mk
  exact continuous_vec e (continuous_subtype_val.comp continuous_fst)
    ((continuous_Q.comp continuous_snd).div (continuous_subtype_val.comp continuous_fst)
      (fun v => v.1.2)) continuous_snd

theorem chart_covers (v : Cone e) (hx : v.1 (ix e) ≠ 0) :
    ∃ w, chart e w = v := by
  refine ⟨(⟨v.1 (ix e),hx⟩,fun j => v.1 (iz e j)),Subtype.ext ?_⟩
  change vec e (v.1 (ix e)) (Q (fun j => v.1 (iz e j)) / v.1 (ix e))
    (fun j => v.1 (iz e j)) = v.1
  rw [← v.2.2]
  rw [mul_comm, mul_div_cancel_right₀ _ hx,vec_eta]

/-- Every nonzero quadric-cone point on the boundary x=0 is joined by
an explicit polynomial path to the chart x≠0. No connectivity assumption
on any geometric model enters this construction. -/
theorem joined_chart (v : Cone e) :
    ∃ w : {x : ℂ // x ≠ 0} × (I → ℂ), Joined v (chart e w) := by
  classical
  by_cases hx : v.1 (ix e) ≠ 0
  · obtain ⟨w,hw⟩ := chart_covers e v hx
    exact ⟨w,hw ▸ Joined.refl v⟩
  have hx0 : v.1 (ix e) = 0 := not_ne_iff.mp hx
  let y := v.1 (iy e)
  let z : I → ℂ := fun i => v.1 (iz e i)
  have hQ : Q z = 0 := by
    change Q (fun i => v.1 (iz e i)) = 0
    rw [← v.2.2,hx0,zero_mul]
  by_cases hz : z = 0
  · have hy : y ≠ 0 := by
      intro hy
      apply v.2.1
      rw [← vec_eta e v.1,hx0]
      change vec e 0 y z = 0
      rw [hy,hz]
      funext j
      simp [vec]
      cases e j with
      | none => rfl
      | some t => cases t <;> rfl
    let j : I := Classical.arbitrary I
    let w : I → ℂ := Pi.single j 1
    have hwQ : Q w = 1 := by
      unfold Q w
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    let g : ℂ → Cone e := fun t =>
      ⟨vec e (t^2 / y) y (t • w),vec_mem e _ _ _
        (by unfold Q; simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
            have he := hwQ
            unfold Q at he
            rw [he,mul_one]
            field_simp [hy]) (Or.inr (Or.inl hy))⟩
    have hg : Continuous g := by
      apply Continuous.subtype_mk
      exact continuous_vec e ((continuous_id.pow 2).div_const y) continuous_const
        (continuous_id.smul continuous_const)
    have hg0 : g 0 = v := by
      apply Subtype.ext
      change vec e (0^2 / y) y (0 • w) = v.1
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_smul]
      rw [← hz,← hx0]
      exact vec_eta e v.1
    have hg1x : (g 1).1 (ix e) ≠ 0 := by
      change vec e (1^2/y) y (1 • w) (ix e) ≠ 0
      simp [hy]
    obtain ⟨q,hq⟩ := chart_covers e (g 1) hg1x
    refine ⟨q,?_⟩
    rw [hq,← hg0]
    exact (PathConnectedSpace.joined (0 : ℂ) 1).map hg
  · obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    let w : I → ℂ := Pi.single j (y/(2*z j))
    have hwB : 2 * B z w = y := by
      unfold B w
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
        field_simp [hj]
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    let g : ℂ → Cone e := fun t =>
      ⟨vec e t (y+t*Q w) (z+t • w),vec_mem e _ _ _
        (by rw [Q_add_smul,hQ,zero_add]; rw [show 2*t*B z w = t*y by rw [mul_comm 2 t,mul_assoc,hwB]]
            ring)
        (by by_cases ht : t=0
            · right; right; simpa [ht] using hz
            · exact Or.inl ht)⟩
    have hg : Continuous g := by
      apply Continuous.subtype_mk
      exact continuous_vec e continuous_id
        (continuous_const.add (continuous_id.mul continuous_const))
        (continuous_const.add (continuous_id.smul continuous_const))
    have hg0 : g 0 = v := by
      apply Subtype.ext
      change vec e 0 (y+0*Q w) (z+0 • w) = v.1
      simp only [zero_mul,add_zero,zero_smul]
      rw [← hx0]
      exact vec_eta e v.1
    have hg1x : (g 1).1 (ix e) ≠ 0 := by
      change vec e 1 (y+1*Q w) (z+1 • w) (ix e) ≠ 0
      simp
    obtain ⟨q,hq⟩ := chart_covers e (g 1) hg1x
    refine ⟨q,?_⟩
    rw [hq,← hg0]
    exact (PathConnectedSpace.joined (0 : ℂ) 1).map hg

theorem pathConnected_cone : PathConnectedSpace (Cone e) := by
  letI : PathConnectedSpace {x : ℂ // x ≠ 0} := punctured_complex_pathConnected
  refine ⟨⟨chart e (⟨1,one_ne_zero⟩,0)⟩,?_⟩
  intro v u
  obtain ⟨a,ha⟩ := joined_chart e v
  obtain ⟨b,hb⟩ := joined_chart e u
  exact ha.trans (((PathConnectedSpace.joined a b).map (continuous_chart e)).trans hb.symm)

theorem mk_mem_quadric_iff (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Zeros (quadricIdeal e) ↔
    v (ix e) * v (iy e) = Q (fun j => v (iz e j)) := by
  rw [mem_zeros_mk]
  have hev : eval v (quadricPolynomial e) =
      v (ix e) * v (iy e) - Q (fun j => v (iz e j)) := by
    simp [quadricPolynomial,Q]
  constructor
  · intro h
    have hh := h _ (Ideal.subset_span (Set.mem_singleton _)) 2 (quadricPolynomial_homogeneous e)
    rw [hev,sub_eq_zero] at hh
    exact hh
  · intro h
    have hk : quadricIdeal e ≤ RingHom.ker (eval v) := by
      rw [quadricIdeal,Ideal.span_le]
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      change quadricPolynomial e ∈ RingHom.ker (eval v)
      rw [RingHom.mem_ker,hev,sub_eq_zero]
      exact h
    intro f hf d hd
    exact RingHom.mem_ker.mp (hk hf)

theorem pathConnected_hyperbolicQuadric : PathConnectedSpace (Zeros (quadricIdeal e)) := by
  letI := pathConnected_cone e
  let g : Cone e → Zeros (quadricIdeal e) := fun v =>
    ⟨Projectivization.mk ℂ v.1 v.2.1,(mk_mem_quadric_iff e _ _).mpr v.2.2⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply (continuous_mk' N).comp
    exact continuous_subtype_val.subtype_mk _
  have hs : Function.Surjective g := by
    intro p
    let v := p.1.rep
    have hv := p.1.rep_nonzero
    have hp : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
    have he := (mk_mem_quadric_iff e v hv).mp (hp.symm ▸ p.2)
    exact ⟨⟨v,hv,he⟩,Subtype.ext hp⟩
  exact hs.pathConnectedSpace hg

theorem hyperbolicQuadric_componentCovered {C : ConstrucoesHodge}
    (W : VariedadeProjetivaLisa)
    (hX : C.an W = XC (quadricIdeal e))
    (x : W.X) (hx : ringKrullDim (W.X.presheaf.stalk x) = 0)
    (hcl : C.cl W 0 (codimSingletonCycle W x 1) ≠ 0) :
    ComponentZeroCovered C W := by
  classical
  letI : PathConnectedSpace (C.an W) := by
    rw [hX]
    exact pathConnected_hyperbolicQuadric e
  refine ⟨inferInstance,?_⟩
  intro i
  refine ⟨x,hx,?_,?_⟩
  · intro hq
    apply hcl
    apply componentCoordinates_injective (C.an W)
    intro j
    rw [Subsingleton.elim j i, hq, map_zero]
  · intro j hj
    exact (hj (Subsingleton.elim j i)).elim

theorem official_hyperbolicQuadric_degree_zero {C : ConstrucoesHodge}
    (hC : Coerente C) (W : VariedadeProjetivaLisa)
    (hX : C.an W = XC (quadricIdeal e))
    (x : W.X) (hx : ringKrullDim (W.X.presheaf.stalk x) = 0)
    (hcl : C.cl W 0 (codimSingletonCycle W x 1) ≠ 0) (a : H2p (C.an W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, C.cl W 0 z = a := by
  classical
  obtain ⟨hfin,hpoint⟩ := hyperbolicQuadric_componentCovered e W hX x hx hcl
  letI : Finite (ZerothHomotopy (C.an W)) := hfin
  letI : Fintype (ZerothHomotopy (C.an W)) := Fintype.ofFinite _
  exact degree_zero_from_component_points hC W hpoint a

#print axioms quadricPolynomial_homogeneous
#print axioms Q_add_smul
#print axioms vec_eta
#print axioms chart_covers
#print axioms joined_chart
#print axioms pathConnected_cone
#print axioms mk_mem_quadric_iff
#print axioms pathConnected_hyperbolicQuadric
#print axioms hyperbolicQuadric_componentCovered
#print axioms official_hyperbolicQuadric_degree_zero
end
end ATK.HodgeHyperbolicQuadric20261231
