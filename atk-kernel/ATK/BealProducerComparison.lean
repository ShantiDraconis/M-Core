import ATK.BealCompleto
import ATK.BealReduction
import ATK.BealFourFourTwo

/-!
A37 / A41: distinguish the historical small-exponent producer from the
current residual producer. Neither is proved here. The reverse comparison
requires B8 but not B2, because the exponent gcd bound is already assumed.
The B8 proposition itself must be established with its exact quantifiers;
its name is not a certificate.
-/
namespace ATK.BealProducerComparison
open ATK.Conditional.Beal ATK.BealCompleto ATK.BealDarmonMerel
open ATK.BealFermatDescent ATK.BealFourFourTwo ATK.BealReduction

theorem old_implies_final (h : GCDLowerBoundSmallExponents) :
    ExclusaoResidualFinal := by
  intro a b c x y z ha hb hc hR hab heq
  obtain ⟨hx, hy, hz, hg, _⟩ := hR
  obtain ⟨p, hp, hpa, hpb, _⟩ :=
    (one_lt_gcd_iff ha).mp (h a b c x y z ha hb hc hx hy hz hg heq)
  exact hp.not_dvd_one (by rw [← hab.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb)

theorem final_implies_old_of_B8 (hDM : DarmonMerel)
    (h : ExclusaoResidualFinal) : GCDLowerBoundSmallExponents := by
  intro a b c x y z ha hb hc hx hy hz hg heq
  apply (one_lt_gcd_iff ha).mpr
  by_cases hab : Nat.Coprime a b
  · exfalso
    by_cases h442 : 4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z
    · exact sem_solucao_442 h442.1 h442.2.1 h442.2.2 ha hb heq
    by_cases h424 : 4 ∣ x ∧ 2 ∣ y ∧ 4 ∣ z
    · exact sem_solucao_424 h424.1 h424.2.1 h424.2.2 ha hb heq
    by_cases h244 : 2 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z
    · exact sem_solucao_244 h244.1 h244.2.1 h244.2.2 ha hb heq
    by_cases hsq : 4 ≤ Nat.gcd x y ∧ 2 ∣ z
    · exact sem_solucao_dm_sq hDM.1 hsq.1 (Nat.gcd_dvd_left x y)
        (Nat.gcd_dvd_right x y) hsq.2 ha hb hab heq
    by_cases hcu : 3 ≤ Nat.gcd x y ∧ 3 ∣ z
    · exact sem_solucao_dm_cube hDM.2 hcu.1 (Nat.gcd_dvd_left x y)
        (Nat.gcd_dvd_right x y) hcu.2 ha hb hab heq
    exact h a b c x y z ha hb hc ⟨hx,hy,hz,hg,h442,h424,h244,hsq,hcu⟩ hab heq
  · obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hab
    exact ⟨p,hp,hpa,hpb,primo_ab_divide_c hp (by omega) (by omega) heq hpa hpb⟩

theorem old_iff_final_of_B8 (hDM : DarmonMerel) :
    GCDLowerBoundSmallExponents ↔ ExclusaoResidualFinal :=
  ⟨old_implies_final, final_implies_old_of_B8 hDM⟩

end ATK.BealProducerComparison

#print axioms ATK.BealProducerComparison.old_implies_final
#print axioms ATK.BealProducerComparison.final_implies_old_of_B8
#print axioms ATK.BealProducerComparison.old_iff_final_of_B8
