import ATK.DeBruijnNewman
import ATK.DBNFechado
import ATK.DInfinito

namespace ATK.RepresentativeProofs

/-- Row 1457: this direction does not require BddBelow S.
    The unbounded case uses exactly the repository's real sInf convention.
    This neither proves RH nor proves BddBelow S. -/
theorem Lambda_le_zero_of_rh_without_bddBelow
    (h : RiemannHypothesis) : ATK.DBN.Lambda ≤ 0 := by
  by_cases hb : BddBelow ATK.DBN.S
  · exact ATK.DBN.Lambda_le_zero_of_rh hb h
  · exact le_of_eq (ATK.DBN.Lambda_nao_limitado hb)

/-- Row 973/1100 is a local counterexample input; expose its true logical
    meaning as a universally proven implication rather than posit a zero. -/
theorem zeroFora_iff_not_RH :
    Nonempty ATK.ForaDaLinha.ZeroFora ↔ ¬ RiemannHypothesis :=
  ATK.ForaDaLinha.nao_riemann_iff.symm

theorem zeroFora_forces_positive_dInf :
    Nonempty ATK.ForaDaLinha.ZeroFora → 0 < ATK.DInfinito.dInf := by
  rintro ⟨rho⟩
  exact ATK.DInfinito.dInf_pos_of_zeroFora rho

/-- Row 962 is precisely RH, not a free source of a terminal witness. -/
theorem empty_zeroFora_iff_RH :
    IsEmpty ATK.ForaDaLinha.ZeroFora ↔ RiemannHypothesis :=
  ATK.ForaDaLinha.riemann_iff_vazio.symm

#print axioms ATK.RepresentativeProofs.Lambda_le_zero_of_rh_without_bddBelow
#print axioms ATK.RepresentativeProofs.zeroFora_iff_not_RH
#print axioms ATK.RepresentativeProofs.zeroFora_forces_positive_dInf
#print axioms ATK.RepresentativeProofs.empty_zeroFora_iff_RH

end ATK.RepresentativeProofs
