import ATK.FltRegular.NumberTheory.Cyclotomic.UnitLemmas
import ATK.DeBruijnNewman
import ATK.TerminalWitnesses

open scoped nonZeroDivisors NumberField
open IsCyclotomicExtension NumberField Polynomial IsCMField

namespace ATK.Round14

/-- The source's conjugation identity does not need primality of p. -/
theorem complexConj_zeta_no_prime {p : ℕ} [NeZero p] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (hp : 2 < p) :
    haveI := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
    complexConj K ζ = ζ⁻¹ := by
  let _ := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
  let η := (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne p)).unit
  have hη : η ∈ Units.torsion K := by
    refine (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨p, NeZero.pos p, ?_⟩)
    ext
    exact hζ.pow_eq_one
  exact complexConj_torsion (K := K) ⟨η, hη⟩

#print axioms complexConj_zeta_no_prime
#print axioms complexConj_zeta
#print axioms unit_inv_conj_not_neg_zeta_runity_aux
#print axioms ATK.DBN.Lambda_vazio
#print axioms ATK.DBN.Lambda_nao_limitado
#print axioms ATK.TerminalWitnesses.assemble
#print axioms ATK.TerminalWitnesses.terminal

end ATK.Round14
