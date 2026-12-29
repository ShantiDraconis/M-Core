import ATK.FermatOnze
import ATK.FermatTreze
import ATK.FermatDezessete
import ATK.FermatDezenove

open NumberField
open IsCyclotomicExtension.Rat

namespace ExactCyclotomicConsumers

theorem seven (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) ∧ IsPrincipalIdealRing (𝓞 K) :=
  ⟨ATK.HipotesesPID.pid2_sete K, ATK.HipotesesPID.pid5_sete K⟩

theorem eleven (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {11} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) ∧ IsPrincipalIdealRing (𝓞 K) := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ⟨pid2 11 (ATK.FermatOnze.hip2_onze K), pid5 11 (ATK.FermatOnze.hip5_onze K)⟩

theorem thirteen (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {13} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) ∧ IsPrincipalIdealRing (𝓞 K) := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact ⟨pid2 13 (ATK.FermatTreze.hip2_treze K), pid5 13 (ATK.FermatTreze.hip5_treze K)⟩

theorem seventeen (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {17} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) ∧ IsPrincipalIdealRing (𝓞 K) := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact ⟨pid2 17 (ATK.FermatDezessete.hip2_dezessete K),
    pid5 17 (ATK.FermatDezessete.hip5_dezessete K)⟩

theorem nineteen (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) ∧ IsPrincipalIdealRing (𝓞 K) := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact ⟨pid2 19 (ATK.FermatDezenove.hip2_dezenove K),
    pid5 19 (ATK.FermatDezenove.hip5_dezenove K)⟩

#print axioms seven
#print axioms eleven
#print axioms thirteen
#print axioms seventeen
#print axioms nineteen
end ExactCyclotomicConsumers
