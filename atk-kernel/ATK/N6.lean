import ATK.ZeroClasses.Hadamard
import ATK.N6Folha
import ATK.TransporteDBN

/-!
# ATK — N6 (de Bruijn, 1950): `S ≠ ∅`, sem hipóteses

* **`deBruijn_ATK`**: `1/8 ∈ S` na escala do ATK (`H₀ = gXi/2`).
* **`deBruijn`**: `ZerosReais (1/2)` na escala padrão (`ATK.TransporteDBN`, `t ↦ t/4`), isto é, `Λ ≤ 1/2`
  assim que `S` for limitado inferiormente (N7, Newman).
* **`S_nonempty`**: `ATK.DBN.S.Nonempty`, a folha `hne` de `ATK.TransporteDBN.ponteDBN_de_folhas`.

Composição: `ATK.ZeroClasses.Hadamard.xi_hadamard` (`ξ = e^{A+Bs}·P`) → `ATK.N6Folha.S_nonempty_de_hadamard`
(aproximantes reais `∏_{|Im ρ| ≤ N} (1 − z/γ)`, `γ = −i(ρ − ½)`, coeficientes reais pela involução `ρ ↦ 1 − ρ̄`,
limite `= gXi/gXi(0)` porque a paridade força `B + Σ 1/ρ = 0`) → `ATK.N6Montagem.S_nonempty_de_aproximantes`
(contração de faixa de de Bruijn + Hurwitz).

Classificação: **resultado publicado** (de Bruijn 1950), agora com certificado no kernel. Não diz nada sobre RH
(que é `0 ∈ S`); RH continua OPEN_MATH.
-/

namespace ATK.N6

theorem deBruijn_ATK : (1 / 8 : ℝ) ∈ ATK.DBN.S :=
  ATK.N6Folha.S_nonempty_de_hadamard ATK.ZeroClasses.Hadamard.xi_hadamard

theorem deBruijn : ATK.ZeroClasses.PontesRH.ZerosReais (1 / 2) := by
  rw [ATK.TransporteDBN.zerosReais_iff]
  norm_num
  exact deBruijn_ATK

theorem S_nonempty : ATK.DBN.S.Nonempty := ⟨_, deBruijn_ATK⟩

end ATK.N6

#print axioms ATK.N6.deBruijn_ATK
#print axioms ATK.N6.deBruijn
#print axioms ATK.N6.S_nonempty
