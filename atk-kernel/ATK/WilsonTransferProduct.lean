import ATK.WilsonTransferKernel

/-! Exact correspondence of finite time slice kernels and the original
Wilson Boltzmann weight, with the independent product Haar coordinates. -/
namespace ATK.WilsonTransferProduct
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open ATK.WilsonTransferSlice ATK.WilsonTransferPositive
open MeasureTheory
variable {d L : ℕ} [NeZero L]

def edge (d L : ℕ) [NeZero L] :
    (ZMod L × (Sitio d L ⊕ (Sitio d L × Fin d))) ≃ (Sitio (d+1) L × Fin (d+1)) where
  toFun p := match p.2 with
    | .inl x => (site p.1 x,0)
    | .inr q => (site p.1 q.1,q.2.succ)
  invFun p := (p.1 0, Fin.cases (Sum.inl (Fin.tail p.1))
    (fun j => Sum.inr (Fin.tail p.1,j)) p.2)
  left_inv := by
    rintro ⟨t,x | ⟨x,j⟩⟩ <;> simp [site]
  right_inv := by
    rintro ⟨x,i⟩
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [site, Fin.cons_self_tail]

variable {G : Type*} [MeasurableSpace G]

noncomputable def reindex : ((ZMod L × (Sitio d L ⊕ (Sitio d L × Fin d))) → G) ≃ᵐ
    ElosP (d+1) L G :=
  MeasurableEquiv.piCongrLeft (fun _ => G) (edge d L)

theorem reindex_preserves (ν : Measure G) [IsProbabilityMeasure ν] :
    MeasurePreserving (reindex (G := G) (d := d) (L := L))
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) :=
  measurePreserving_piCongrLeft (fun _ => ν) (edge d L)

theorem reindex_temporal (z : (ZMod L × (Sitio d L ⊕ (Sitio d L × Fin d))) → G)
    (t : ZMod L) (x : Sitio d L) :
    reindex z (site t x,0) = z (t,Sum.inl x) := by
  change reindex z (edge d L (t, Sum.inl x)) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

theorem reindex_spatial (z : (ZMod L × (Sitio d L ⊕ (Sitio d L × Fin d))) → G)
    (t : ZMod L) (x : Sitio d L) (j : Fin d) :
    reindex z (site t x,j.succ) = z (t,Sum.inr (x,j)) := by
  change reindex z (edge d L (t, Sum.inr (x,j))) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

variable {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance : MeasurableSpace (SU N) := borel _

theorem actual_Haar_reindex :
    MeasurePreserving (reindex (G := SU N) (d := d) (L := L))
      (Measure.pi fun _ => suHaar) (Measure.pi fun _ => suHaar) := by
  letI := suHaar_probability (N := N)
  exact reindex_preserves suHaar

theorem actual_Boltzmann_step_product (β : ℝ) (U : ElosP (d+1) L (SU N)) :
    Real.exp (-β * wilson suTrace (curry U)) =
      ∏ t : ZMod L, K β (temporal (curry U) t)
        (fun p => spatial (curry U) t p.1 p.2)
        (fun p => spatial (curry U) (t+1) p.1 p.2) := by
  rw [wilson_exact_step_sum suTrace ATK.WilsonSiteReflection.suTrace_inverse]
  rw [Finset.mul_sum, Real.exp_sum]
  rfl

#print axioms edge
#print axioms reindex_preserves
#print axioms reindex_temporal
#print axioms reindex_spatial
#print axioms actual_Haar_reindex
#print axioms actual_Boltzmann_step_product
end ATK.WilsonTransferProduct
