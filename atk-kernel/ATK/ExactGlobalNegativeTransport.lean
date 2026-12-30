import ATK.ClosedMathReal
namespace ATK.ClosedMathReal
open ATK.Termos

/-- The historic combined negative target is precisely a signed disjunction
of its five concrete targets; no negative witness is produced by this law. -/
theorem real_negative_iff_original_branches :
    (¬ EnunciadosReais) ↔
      (¬ RiemannHypothesis) ∨
      (¬ ATK.Conditional.Beal.BealConjectureQ) ∨
      (¬ NSReal) ∨
      (¬ ATK.LigacaoPNP.PneNPQ) ∨
      (¬ ATK.BSDRefinada.ClayBSDCompleto) := by
  unfold EnunciadosReais
  push Not
  tauto

/-- Three branches are transported through the original certified equivalences.
This is a decomposition of the same obligation, not an additional conjecture. -/
theorem real_negative_iff_residual_branches :
    (¬ EnunciadosReais) ↔
      (¬ RH.produtorQ) ∨
      (¬ Beal.produtor) ∨
      (¬ NSReal) ∨
      (¬ PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT) ∨
      (¬ ATK.BSDRefinada.ClayBSDCompleto) := by
  rw [real_negative_iff_original_branches, lacuna_rh_iff, lacuna_beal_iff, lacuna_pnp_iff]

/-- Feed the actual historic consumer, retaining the entire signed family
instead of narrowing to an arbitrary single refutation. -/
theorem original_consumer_of_negative_branch {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (h : (¬ RH.produtorQ) ∨ (¬ Beal.produtor) ∨ (¬ NSReal) ∨
      (¬ PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT) ∨
      (¬ ATK.BSDRefinada.ClayBSDCompleto)) :
    IsEmpty (LacunasQ H Y) :=
  sem_lacunas_se_refutado (real_negative_iff_residual_branches.mpr h)

end ATK.ClosedMathReal
#print axioms ATK.ClosedMathReal.real_negative_iff_original_branches
#print axioms ATK.ClosedMathReal.real_negative_iff_residual_branches
#print axioms ATK.ClosedMathReal.original_consumer_of_negative_branch
