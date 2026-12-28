import ATK.MordellWeilNumero
import ATK.ZeroClasses.BDSemPotencia
import ATK.ContracaoDN
import ATK.FltRegular.SmallNumbers.Seven.Hipoteses

/-!
# Raízes abertas do grafo de transportes (28/12): consumidores reproduzidos

Para quatro das 64 raízes abertas do registro mestre (blob `2627cba`), o kernel já tem o termo
no único uso concreto do consumidor, ou dispensa a hipótese:

* **1884, 1887** (`IsCyclotomicExtension.Rat.pid2`, `pid5`): a hipótese é parâmetro de um lema de
  biblioteca e não vale para `n` genérico. Em `n = 7` sai como termo fechado
  (`ATK.HipotesesPID.hip2_sete`, `hip5_sete`) e os consumidores originais são reproduzidos.
* **2028** (`MordellWeilCorpo.fraco_de_finito`): a hipótese `(Set.range (phi R)).Finite` é
  parâmetro para um corpo `F` qualquer. Sobre corpo de números ela é `MordellWeilNumero.finito_phi`.
* **1097** (`ContracaoDN.contracao_impossivel`): a conclusão do consumidor vale sem `PisoLog`
  (`ZeroClasses.BDSemPotencia.contracao_impossivel_incond`), com o mesmo `DN`.

Nada aqui prova a hipótese genérica de nenhuma dessas linhas.
-/

open NumberField

namespace ATK.RaizesReplay20261228

/-- Linha 2028: hipótese exata do consumidor, sobre corpo de números. -/
theorem raiz2028_numero {K : Type*} [Field K] [NumberField K] (R : MordellWeilCorpo.Raizes K)
    [DecidableEq K] [NeZero (2 : K)] : (Set.range (MordellWeilCorpo.phi R)).Finite :=
  MordellWeilNumero.finito_phi R

/-- Linha 2028: consumidor original reproduzido. -/
theorem consumidor2028_numero {K : Type*} [Field K] [NumberField K]
    (R : MordellWeilCorpo.Raizes K) [DecidableEq K] [NeZero (2 : K)] :
    (nsmulAddMonoidHom (α := MordellWeilCorpo.Pt R) 2).range.FiniteIndex :=
  MordellWeilCorpo.fraco_de_finito (raiz2028_numero R)

/-- Linha 1097: a conclusão do consumidor, sem a hipótese `PisoLog`. -/
theorem consumidor1097_sem_hipotese :
    ¬ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ATK.Conditional.Riemann.DN (2 * N) ≤ q * ATK.Conditional.Riemann.DN N :=
  ATK.ZeroClasses.BDSemPotencia.contracao_impossivel_incond

/-- Linha 1097: o consumidor original tem exatamente essa conclusão. -/
theorem consumidor1097_mesmo_tipo (h : ATK.ContracaoDN.PisoLog) :
    ATK.ContracaoDN.contracao_impossivel h = consumidor1097_sem_hipotese := rfl

/-- Linhas 1884 e 1887: consumidores originais `pid2` e `pid5` reproduzidos em `n = 7`. -/
theorem consumidores1884_1887 (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {7} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) ∧ IsPrincipalIdealRing (𝓞 K) :=
  ⟨ATK.HipotesesPID.pid2_sete K, ATK.HipotesesPID.pid5_sete K⟩

end ATK.RaizesReplay20261228
