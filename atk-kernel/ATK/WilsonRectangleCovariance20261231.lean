import ATK.WilsonConditionalHamming20261231
import ATK.WilsonSUConditionalRectangle20261231

/-! Exact finite Wilson connected event covariance bound.  Both
complementary exterior sectors and all local event weights are kept.
The right side contains the actual exterior Bernoulli variance, not an
ambient volume or a division by a possibly zero event probability. -/
open MeasureTheory Set
open scoped ENNReal
open ATK.BaseWilsonMedida ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer
namespace ATK.SpecialUnitaryWilsonProducer
variable {N : Type*} [Fintype N] [DecidableEq N]
attribute [local instance] suLocalMS suLocalBorel suLocalInv
  matrixLocalSecondCountable suLocalSecondCountable suLocalT2 suLocalTopGroup
variable {d L : ℕ} [NeZero L]

noncomputable def rectReal (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → SU N)) (B : Set (ExteriorIndex s → SU N)) : ℝ :=
  (suWilson (N:=N) d L β).real (siteSplit s ⁻¹' (A ×ˢ B))

theorem rectReal_nonneg (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → SU N)) (B : Set (ExteriorIndex s → SU N)) :
    0≤rectReal s β A B := ENNReal.toReal_nonneg

theorem rectReal_local_split (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → SU N)) (B : Set (ExteriorIndex s → SU N))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    rectReal s β A B+rectReal s β Aᶜ B=rectReal s β univ B := by
  letI := actual_su_probability (N:=N) (d:=d) (L:=L) β
  let μ := suWilson (N:=N) d L β
  let f := siteSplit (G:=SU N) s
  have hd : Disjoint (f ⁻¹' (A ×ˢ B)) (f ⁻¹' (Aᶜ ×ˢ B)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.1 hx.1
  have hmeas : MeasurableSet (f ⁻¹' (Aᶜ ×ˢ B)) := f.measurable (hA.compl.prod hB)
  have hU : (f ⁻¹' (A ×ˢ B)) ∪ (f ⁻¹' (Aᶜ ×ˢ B)) = f ⁻¹' (univ ×ˢ B) := by
    ext x
    change ((f x).1∈A ∧ (f x).2∈B) ∨ ((f x).1∉A ∧ (f x).2∈B) ↔
      (f x).1∈univ ∧ (f x).2∈B
    simp only [mem_univ,true_and]
    tauto
  unfold rectReal
  rw [← measureReal_union hd hmeas,hU]

theorem rectReal_exterior_split (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → SU N)) (B : Set (ExteriorIndex s → SU N))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    rectReal s β A B+rectReal s β A Bᶜ=rectReal s β A univ := by
  letI := actual_su_probability (N:=N) (d:=d) (L:=L) β
  let f := siteSplit (G:=SU N) s
  have hd : Disjoint (f ⁻¹' (A ×ˢ B)) (f ⁻¹' (A ×ˢ Bᶜ)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.2 hx.2
  have hmeas : MeasurableSet (f ⁻¹' (A ×ˢ Bᶜ)) := f.measurable (hA.prod hB.compl)
  have hU : (f ⁻¹' (A ×ˢ B)) ∪ (f ⁻¹' (A ×ˢ Bᶜ)) = f ⁻¹' (A ×ˢ univ) := by
    ext x
    change ((f x).1∈A ∧ (f x).2∈B) ∨ ((f x).1∈A ∧ (f x).2∉B) ↔
      (f x).1∈A ∧ (f x).2∈univ
    simp only [mem_univ,and_true]
    tauto
  unfold rectReal
  rw [← measureReal_union hd hmeas,hU]

theorem rectReal_full (s : Sitio d L) (β : ℝ) :
    rectReal (N:=N) s β univ univ=1 := by
  letI := actual_su_probability (N:=N) (d:=d) (L:=L) β
  unfold rectReal Measure.real
  simp

theorem rectReal_minorization (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → SU N)) (B : Set (ExteriorIndex s → SU N))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (Real.exp (-(|β| *(6*(Fintype.card N:ℝ)*(d:ℝ)^2)))*
      (suSiteHaar (N:=N) d).real A)*rectReal s β univ B ≤ rectReal s β A B := by
  letI := actual_su_probability (N:=N) (d:=d) (L:=L) β
  have h := (actual_suWilson_rectangle_comparison s β A B hA hB).1
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) h
  simpa only [rectReal,Measure.real,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using hh

/-- Both complementary exterior sectors are constrained by the same
Haar minorizer. The exact upper covariance coefficient is therefore
C times q(1−q), including the cases q=0 and q=1. -/
theorem actual_suWilson_rectangle_covariance (s : Sitio d L) (β : ℝ)
    (A : Set (Fin d → SU N)) (B : Set (ExteriorIndex s → SU N))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |rectReal s β A B-rectReal s β A univ*rectReal s β univ B| ≤
      conditionalInfluenceCoeff (N:=N) d β *
        rectReal s β univ B * (1-rectReal s β univ B) := by
  letI := suSiteHaar_probability (N:=N) (d:=d)
  let ε := Real.exp (-(|β| *(6*(Fintype.card N:ℝ)*(d:ℝ)^2)))
  let lo := ε*(suSiteHaar (N:=N) d).real A
  let C := conditionalInfluenceCoeff (N:=N) d β
  let p := rectReal s β A univ
  let q := rectReal s β univ B
  let r := rectReal s β univ Bᶜ
  let j := rectReal s β A B
  let k := rectReal s β A Bᶜ
  change |j-p*q|≤C*q*(1-q)
  have hqr : q+r=1 := by
    change rectReal s β univ B+rectReal s β univ Bᶜ=1
    rw [rectReal_exterior_split s β univ B MeasurableSet.univ hB,rectReal_full]
  have hjk : j+k=p := rectReal_exterior_split s β A B hA hB
  have hq : 0≤q := rectReal_nonneg s β univ B
  have hr : 0≤r := rectReal_nonneg s β univ Bᶜ
  have hlowJ : lo*q≤j := rectReal_minorization s β A B hA hB
  have hlowK : lo*r≤k := rectReal_minorization s β A Bᶜ hA hB.compl
  have hcompJ := rectReal_minorization s β Aᶜ B hA.compl hB
  have hcompK := rectReal_minorization s β Aᶜ Bᶜ hA.compl hB.compl
  have hlocalJ := rectReal_local_split s β A B hA hB
  have hlocalK := rectReal_local_split s β A Bᶜ hA hB.compl
  have hhaar : (suSiteHaar (N:=N) d).real A + (suSiteHaar (N:=N) d).real Aᶜ=1 := by
    rw [measureReal_add_measureReal_compl hA]; simp [Measure.real]
  have hmass : ε*(suSiteHaar (N:=N) d).real Aᶜ=ε-lo := by
    dsimp [lo]
    have he := congrArg (fun x : ℝ => ε*x) hhaar
    linarith only [he]
  have hC : C=1-ε := rfl
  change ε*(suSiteHaar (N:=N) d).real Aᶜ*q≤rectReal s β Aᶜ B at hcompJ
  change ε*(suSiteHaar (N:=N) d).real Aᶜ*r≤rectReal s β Aᶜ Bᶜ at hcompK
  change j+rectReal s β Aᶜ B=q at hlocalJ
  change k+rectReal s β Aᶜ Bᶜ=r at hlocalK
  rw [hmass] at hcompJ hcompK
  have hupperJ : j≤(lo+C)*q := by rw [hC]; linarith
  have hupperK : k≤(lo+C)*r := by rw [hC]; linarith
  have hU := mul_le_mul_of_nonneg_right hupperJ hr
  have hL := mul_le_mul_of_nonneg_right hlowK hq
  have hU' := mul_le_mul_of_nonneg_right hupperK hq
  have hL' := mul_le_mul_of_nonneg_right hlowJ hr
  have hid : j-p*q=j*r-k*q := by
    rw [← hjk,show r=1-q by linarith]
    ring
  rw [hid,show 1-q=r by linarith]
  apply abs_le.mpr
  constructor <;> nlinarith only [hU,hL,hU',hL']

#print axioms rectReal_local_split
#print axioms rectReal_exterior_split
#print axioms rectReal_full
#print axioms rectReal_minorization
#print axioms actual_suWilson_rectangle_covariance
end ATK.SpecialUnitaryWilsonProducer
