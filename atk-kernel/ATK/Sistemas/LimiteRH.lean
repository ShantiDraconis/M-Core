import ATK.BaezDuarteBridge
import ATK.ForaDaLinha
import ATK.Discovery.LeisInfinitesimais

/-!
# Limite exato de `D_N` no infinito (finito, hiper-real e piso)

`D_N` é decrescente e `≥ 0` (`DN_antitone`, `DN_nonneg`), logo converge para
`D_∞ := inf_N D_N` (`DN_tendsto_iInf`). Aqui o limite fica registrado como **valor exato**, não como
"0 ou não 0":

* `stdPart_DN`: parte padrão do hiper-real `[D_N]` é `D_∞`;
* `stdPart_DN_hiper`: para **qualquer** índice hiperinteiro infinito `H = [h(n)]` (`h → ∞`),
  `st(D_H) = D_∞`;
* `piso_Dinf`: um zero `ρ` com `1/2 < Re ρ < 1` força `m(ρ)² ≤ D_∞` (piso de `ForaDaLinha`);
* `anula_iff_Dinf`: `D_N → 0 ⇔ D_∞ = 0`; `riemann_of_Dinf`: `D_∞ = 0 ⇒ RH`.

O valor de `D_∞` é desconhecido: `D_∞ = 0` é exatamente a obrigação O1 (`PROOF_REQUIRED`). Cotas
superiores numéricas de `D_∞` vêm de `D_∞ ≤ D_N` (`Dinf_le`) com `D_N` certificado por intervalos.
-/

open Filter Topology ArchimedeanClass Hyperreal

namespace ATK.Sistemas.LimiteRH

open ATK.Conditional.Riemann ATK.RiemannConcrete

/-- `D_∞ = inf_N D_N`. -/
noncomputable def Dinf : ℝ := ⨅ N, DN N

theorem bdd : BddBelow (Set.range DN) := ⟨0, by rintro _ ⟨n, rfl⟩; exact DN_nonneg n⟩

theorem Dinf_nonneg : 0 ≤ Dinf := le_ciInf fun N => DN_nonneg N

theorem Dinf_le (N : ℕ) : Dinf ≤ DN N := ciInf_le bdd N

theorem tendsto_Dinf : Tendsto DN atTop (𝓝 Dinf) := DN_tendsto_iInf

theorem stdPart_DN : stdPart (ofSeq DN) = Dinf := ATK.Discovery.Leis.stdPart_ofSeq tendsto_Dinf

theorem stdPart_DN_hiper {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) :
    stdPart (ofSeq (fun n => DN (h n))) = Dinf :=
  ATK.Discovery.Leis.stdPart_ofSeq (tendsto_Dinf.comp hh)

theorem anula_iff_Dinf : Tendsto DN atTop (𝓝 0) ↔ Dinf = 0 := O1_iff_iInf_zero

theorem riemann_of_Dinf (h : Dinf = 0) : RiemannHypothesis :=
  ATK.BaezDuarteBridge.riemann_of_iInf_zero h

theorem piso_Dinf {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1) :
    ATK.ForaDaLinha.m ρ ^ 2 ≤ Dinf :=
  le_ciInf fun N => ATK.ForaDaLinha.piso_DN hz h0 h1 N

end ATK.Sistemas.LimiteRH

#print axioms ATK.Sistemas.LimiteRH.stdPart_DN
#print axioms ATK.Sistemas.LimiteRH.stdPart_DN_hiper
#print axioms ATK.Sistemas.LimiteRH.anula_iff_Dinf
#print axioms ATK.Sistemas.LimiteRH.riemann_of_Dinf
#print axioms ATK.Sistemas.LimiteRH.piso_Dinf
#print axioms ATK.Sistemas.LimiteRH.Dinf_le
