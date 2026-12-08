import Main
import ATK.BaseRiemannXi
import ATK.ClosedMathCEZ
import ATK.ClosedMathReal
import ATK.DeBruijnNewman
import ATK.ErrosAnaliticos
import ATK.EtaCriterio
import ATK.FechamentoO1
import ATK.ForaDaLinha
import ATK.FracoesFermionsRH
import ATK.Hexagrama
import ATK.HurwitzJensen
import ATK.Indeterminacy
import ATK.JensenTuran
import ATK.LiCriterio
import ATK.NecessidadeRH
import ATK.ProdutoresTN
import ATK.RHTerminal
import ATK.Reformulacoes
import ATK.Termos
import ATK.TruncamentoZero
import ATK.XiAnalitica
import ATK.XiCrescimento
import ATK.ZeroClasses.Abscissa
import ATK.ZeroClasses.BDPonderado
import ATK.ZeroClasses.BDTaxa
import ATK.ZeroClasses.BDTaxaTeta
import ATK.ZeroClasses.BDTheta
import ATK.ZeroClasses.Complementar
import ATK.ZeroClasses.Fronteira
import ATK.ZeroClasses.LagariasHadamard
import ATK.ZeroClasses.LiCompleto
import ATK.ZeroClasses.LiUm
import ATK.ZeroClasses.LiouvilleRH
import ATK.ZeroClasses.LittlewoodMu
import ATK.ZeroClasses.MertensRH
import ATK.ZeroClasses.PiLi
import ATK.ZeroClasses.PiLiRH
import ATK.ZeroClasses.PiUnilateral
import ATK.ZeroClasses.PontesRH
import ATK.ZeroClasses.PsiLog2
import ATK.ZeroClasses.PsiRH
import ATK.ZeroClasses.QuasiRH
import ATK.ZeroClasses.Regions
import ATK.ZeroClasses.TetaExpoente
import ATK.ZeroClasses.Unilateral
import ATK.ZeroClasses.VonKochRH
import ATK.ZeroClasses.Zeta
import ATK.ZeroIncognito
import ATK.ZerosFora
import ATK.ZetaRetangulo
import ATK.ZetaSimetria

/-!
# Herança de RH: o que o ATK ganha com a prova externa

A prova externa `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (módulo `Main`) dá
`riemannHypothesis : RiemannHypothesis` com o enunciado da própria Mathlib e os axiomas
{propext, Classical.choice, Quot.sound}. Este módulo transforma em teoremas incondicionais o que o
ATK já tinha provado como equivalente a RH ou condicionado a RH.

Classe: **consequência** (nenhum teorema novo). Nenhuma flag `OPEN_MATH`/`CLOSED_MATH` é alterada.

* `de_iff`, `de_iff'`: toda equivalência `RH ↔ P` (ou `P ↔ RH`) do ATK vira o teorema `P`.
* §1: corolários nomeados (Báez-Duarte, zeros fora da reta, Li, Jensen, Toeplitz, de Bruijn–Newman,
  von Koch, ψ por um lado só, Mertens, Liouville, π − li, `D_N(σ)`, critério de Euler–Maclaurin).
* §2: descarga de uma hipótese `RiemannHypothesis` (taxa de `D_N(σ)` em `ZeroClasses/BDTaxa`).
* §3: o nó compartilhado com a prova externa: o critério unilateral de Landau (1905).
* §4: lista verificada: 99 equivalências do fecho de `ATK.lean`, cada uma instanciada por `#check`.
  Ficaram fora 4 equivalências de arquivos com `variable` (`TruncamentoToeplitz`,
  `ZeroClasses/Finito`, `ZeroClasses/Hipotetico`) e a tautologia `IntegracaoFCBeal.rh_mesmo_enunciado`.

O que NÃO segue de RH e continua aberto: a O1 (`UniformLogBound`, `D_N ≤ K / log(N + 2)`), mais forte
que RH; a existência de um operador de Hilbert–Pólya; as linhas NS, P vs NP, Hodge, BSD, YM e Beal.

Este módulo não é importado por `ATK.lean` (compilar a prova externa custa horas); construa com
`lake build ATK.HerancaRH`.
-/

set_option autoImplicit false

namespace ATK.HerancaRH

/-- A prova externa de RH, sob um nome do ATK. -/
theorem rh_externa : RiemannHypothesis := _root_.riemannHypothesis

/-- Uma equivalência `RH ↔ P` do ATK vira o teorema `P`. -/
theorem de_iff {P : Prop} (h : RiemannHypothesis ↔ P) : P := h.mp rh_externa

/-- Uma equivalência `P ↔ RH` do ATK vira o teorema `P`. -/
theorem de_iff' {P : Prop} (h : P ↔ RiemannHypothesis) : P := h.mpr rh_externa

/-! ## 1. Corolários nomeados -/

/-- Báez-Duarte (O1m): `D_N → 0`. É o produtor do portão `ATK/Terminal/RH.lean`. -/
theorem herdado_DN : Filter.Tendsto ATK.Conditional.Riemann.DN Filter.atTop (nhds 0) :=
  de_iff ATK.NecessidadeRH.rh_iff_DN

/-- `inf_N D_N = 0`. -/
theorem herdado_iInf_DN : ⨅ N, ATK.Conditional.Riemann.DN N = 0 :=
  de_iff ATK.NecessidadeRH.rh_iff_iInf_DN

/-- Não há zero não trivial fora da reta: `ZeroFora` é vazio. Os teoremas sobre um zero fora
(`condensacao`, `piso_DN`, `finito_de_zero_fora`) passam a ter hipótese vazia. -/
theorem herdado_zeroFora_vazio : IsEmpty ATK.ForaDaLinha.ZeroFora :=
  de_iff ATK.ForaDaLinha.riemann_iff_vazio

/-- `ζ ≠ 0` em `Re s > ½`: a hipótese `SemZeros (1/2)` das rodadas 55–87. -/
theorem herdado_semZeros_meio : ATK.ZeroClasses.QuasiRH.SemZeros (1 / 2) :=
  de_iff' ATK.ZeroClasses.QuasiRH.semZeros_meio_iff

/-- Critério de Li: `λ_n ≥ 0` para todo `n ≥ 1`. -/
theorem herdado_li : ∀ n : ℕ, 1 ≤ n → 0 ≤ ATK.ZeroClasses.LiCompleto.lam n :=
  de_iff ATK.ZeroClasses.LiCompleto.rh_iff_li

/-- Pólya–Jensen: todos os polinômios de Jensen de `Ξ` têm só raízes reais. -/
theorem herdado_jensen :
    ∀ d n, ATK.Laguerre.RealRooted (ATK.JensenPolya.jensen ATK.JensenPolya.γXi d n) :=
  de_iff ATK.Hurwitz.rh_iff_jensen

/-- A matriz de Toeplitz dos coeficientes de `Ξ` é totalmente não negativa. -/
theorem herdado_toeplitz_tn : (ATK.ToeplitzTN.toep ATK.XiTP.aXi).IsTotallyNonneg :=
  de_iff ATK.XiCresc.rh_iff_tn

/-- de Bruijn–Newman: `0 ∈ S`. -/
theorem herdado_dbn : (0 : ℝ) ∈ ATK.DBN.S :=
  de_iff ATK.DBN.rh_iff_zero_mem

/-- von Koch (forma do ATK). -/
theorem herdado_vonKoch : ATK.ZeroClasses.VonKoch.VonKochFraco :=
  de_iff ATK.ZeroClasses.VonKochRH.rh_iff_psi

/-- ψ por um lado só (rodada 87): `ψ(N) − N ≤ A(N + 1)^{½+ε} + K`. -/
theorem herdado_psi_um_lado : ∀ ε : ℝ, 0 < ε → ∃ A K : ℝ, ∀ N : ℕ,
    Chebyshev.psi N - N ≤ A * ((N : ℝ) + 1) ^ (1 / 2 + ε) + K :=
  de_iff ATK.ZeroClasses.Unilateral.rh_iff_psi_le

/-- Mertens (forma fraca do ATK). -/
theorem herdado_mertens : ATK.ZeroClasses.Mertens.MertensFraco :=
  de_iff ATK.ZeroClasses.Mertens.rh_iff_mertens

/-- Liouville: `|L(N)| ≤ C (N + 1)^{½+ε}`. -/
theorem herdado_liouville :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ,
      |ATK.ZeroClasses.LiouvilleRH.Lv N| ≤ C * ((N : ℝ) + 1) ^ (1 / 2 + ε) :=
  de_iff ATK.ZeroClasses.LiouvilleRH.rh_iff_liouville

/-- `π(x) − li(x)` com expoente `½ + ε`. -/
theorem herdado_pi_li : ∀ ε : ℝ, 0 < ε → ATK.ZeroClasses.PiLi.ErroPi (1 / 2 + ε) :=
  de_iff ATK.ZeroClasses.PiLi.rh_iff_pi

/-- Báez-Duarte ponderado: `inf_N D_N(σ) = 0` para todo `σ ∈ (½, 1)`. -/
theorem herdado_DNσ :
    ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → ⨅ N, ATK.ZeroClasses.BDPonderado.DNσ σ N = 0 :=
  de_iff ATK.ZeroClasses.BDTaxa.rh_iff_DNσ

/-- O critério de Euler–Maclaurin de `RHTerminal` (T31) vale. -/
theorem herdado_criterioEM : ATK.ClosedMath.Terminal.CriterioEM :=
  de_iff ATK.ClosedMath.Terminal.rh_iff_criterioEM

/-! ## 2. Descarga de hipótese -/

/-- `D_N(σ) ≤ K N^{−2δ}` para `½ + δ < σ < 1`, agora sem hipótese. A taxa degenera em `σ = ½`
(`δ → 0`): é por isso que a O1 (`D_N ≤ K / log(N + 2)`) não segue de RH. -/
theorem herdado_DNσ_taxa {σ δ : ℝ} (hσ1 : σ < 1) (hδ0 : 0 < δ) (hδ : 1 / 2 + δ < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      ATK.ZeroClasses.BDPonderado.DNσ σ N ≤ K * (N : ℝ) ^ (-(2 * δ)) :=
  ATK.ZeroClasses.BDTaxa.DNσ_taxa_RH rh_externa hσ1 hδ0 hδ

/-! ## 3. Nó compartilhado: o critério unilateral de Landau

As duas provas entram por Landau (1905): uma cota de um lado só para uma soma de primos com pesos
`≥ 0` exclui zeros num semiplano. O ATK aplica a `ψ(N) − N` e a `M(N)` (só `ζ`); a prova externa
aplica a `R_q(x)`, com pesos `Λ(n)(1 − χ_K(n))` em `n ≡ 1 mod q`, e cobre todo `L` de Dirichlet. A
diferença está no que fornece a cota: lá, um argumento de alturas sobre levantamentos theta;
aqui, nenhum produtor (a cota é equivalente a RH). -/

#check @ATK.ZeroClasses.Unilateral.landau
#check @New.LFunction_ne_zero_of_primeRemainder_le
#check @LFunction_eq_zero_re

/-! ## 4. Lista verificada (99 equivalências) -/

#check de_iff ATK.BaseRiemannXi.riemannHypothesis_iff_xi
#check de_iff ATK.BaseRiemannXi.riemannHypothesis_iff_Xi
#check de_iff ATK.CEZ.rh_iff_externa_vazia
#check de_iff' ATK.ClosedMathReal.lacuna_rh_iff
#check de_iff ATK.DBN.rh_iff_H0
#check de_iff ATK.DBN.rh_iff_zero_mem
#check de_iff ATK.ErrosAnaliticos.rh_iff_Mplus
#check de_iff ATK.EtaCriterio.rh_iff_criterioEta
#check de_iff' ATK.FechamentoO1.fecha_O1
#check de_iff' ATK.FechamentoO1.rotaO1_iff_rh
#check de_iff ATK.ForaDaLinha.riemann_iff_vazio
#check de_iff ATK.Fracoes.FermionsRH.rh_iff_continuaAte
#check de_iff ATK.Fracoes.FermionsRH.rh_iff_traco
#check de_iff ATK.ClosedMath.Hexagrama.rh_iff_energia
#check de_iff ATK.Hurwitz.rh_iff_jensen
#check de_iff ATK.Hurwitz.rh_iff_jensen0
#check de_iff' ATK.Indeterminacy.RH_I_iff
#check de_iff ATK.ClosedMath.Jensen.rh_iff_quadrado
#check de_iff ATK.ClosedMath.Jensen.rh_iff_Theta
#check de_iff ATK.Li.rh_iff_li_unitario
#check de_iff ATK.NecessidadeRH.rh_iff_DN
#check de_iff ATK.NecessidadeRH.rh_iff_iInf_DN
#check de_iff' ATK.NecessidadeRH.bdDistSq_iff_rh
#check de_iff' ATK.ProdTN.nonempty_iff_rh
#check de_iff ATK.ProdTN.rh_iff_fatores_positivos
#check de_iff ATK.ClosedMath.Terminal.T25
#check de_iff ATK.ClosedMath.Terminal.T25_xi
#check de_iff ATK.ClosedMath.Terminal.rh_iff_minimos
#check de_iff ATK.ClosedMath.Terminal.T31_iff
#check de_iff ATK.ClosedMath.Terminal.rh_iff_criterioEM
#check de_iff ATK.ClosedMath.Terminal.rh_iff_delta
#check de_iff ATK.Reformulacoes.rh_iff_forma_quadratica
#check de_iff ATK.Reformulacoes.rh_iff_residuo
#check de_iff ATK.Reformulacoes.rh_iff_certificados
#check de_iff' ATK.Termos.RH.exato
#check de_iff ATK.TruncamentoZero.rh_iff_sem_solucao
#check de_iff ATK.XiAnalitica.rh_iff_xiE_direita
#check de_iff ATK.XiAnalitica.rh_iff_disco
#check de_iff ATK.XiCresc.rh_iff_tn
#check de_iff ATK.XiCresc.rh_iff_menores
#check de_iff ATK.XiCresc.rh_iff_genero0
#check de_iff ATK.ZeroClasses.Abscissa.rh_iff_mu
#check de_iff ATK.ZeroClasses.Abscissa.rh_iff_cL
#check de_iff ATK.ZeroClasses.BDTaxa.rh_iff_DNσ
#check de_iff ATK.ZeroClasses.BDTaxaTeta.rh_iff_comTaxa
#check de_iff ATK.ZeroClasses.BDTaxaTeta.rh_iff_comTaxa_perto
#check de_iff ATK.ZeroClasses.BDTheta.rh_iff_Teta
#check de_iff ATK.ZeroClasses.BDTheta.rh_iff_taxa
#check de_iff ATK.ZeroClasses.Complementar.rh_iff_Theta
#check de_iff' ATK.ZeroClasses.Fronteira.ponte_iff_RH
#check de_iff' ATK.ZeroClasses.LagariasHadamard.positividade_iff_RH
#check de_iff' ATK.ZeroClasses.LagariasHadamard.monotonia_iff_RH
#check de_iff ATK.ZeroClasses.LiCompleto.rh_iff_li
#check de_iff ATK.ZeroClasses.LiUm.rh_iff_soma_inv_quad
#check de_iff ATK.ZeroClasses.LiouvilleRH.rh_iff_liouville
#check de_iff ATK.ZeroClasses.LiouvilleRH.rh_iff_liouville_le
#check de_iff ATK.ZeroClasses.LiouvilleRH.rh_iff_liouville_ge
#check de_iff ATK.ZeroClasses.LiouvilleRH.rh_iff_expoente_liouville
#check de_iff ATK.ZeroClasses.LittlewoodMu.rh_iff_DN_classico
#check de_iff ATK.ZeroClasses.Mertens.rh_iff_mertens
#check de_iff ATK.ZeroClasses.PiLi.rh_iff_pi
#check de_iff ATK.ZeroClasses.PiLi.rh_iff_theta
#check de_iff ATK.ZeroClasses.PiLiRH.rh_iff_thetaLog3
#check de_iff ATK.ZeroClasses.PiLiRH.rh_iff_piLog2
#check de_iff ATK.ZeroClasses.PiUnilateral.rh_iff_Teta_le
#check de_iff ATK.ZeroClasses.PiUnilateral.rh_iff_theta_le
#check de_iff ATK.ZeroClasses.PiUnilateral.rh_iff_theta_ge
#check de_iff ATK.ZeroClasses.PiUnilateral.rh_iff_pi_le
#check de_iff ATK.ZeroClasses.PiUnilateral.rh_iff_pi_ge
#check de_iff ATK.ZeroClasses.PontesRH.rh_iff_Z
#check de_iff' ATK.ZeroClasses.PontesRH.semZeros_meio_iff_rh
#check de_iff ATK.ZeroClasses.PontesRH.rh_iff_c
#check de_iff ATK.ZeroClasses.PontesRH.rh_iff_c_le
#check de_iff ATK.ZeroClasses.PontesRH.rh_iff_forall
#check de_iff ATK.ZeroClasses.Koch.rh_iff_psiLog2
#check de_iff ATK.ZeroClasses.Koch.rh_iff_piLog
#check de_iff ATK.ZeroClasses.PsiRH.rh_iff_psiLog3
#check de_iff' ATK.ZeroClasses.QuasiRH.semZeros_meio_iff
#check de_iff ATK.ZeroClasses.Regions.rh_iff_ZL
#check de_iff ATK.ZeroClasses.Regions.rh_iff_Omega
#check de_iff ATK.ZeroClasses.Regions.obrigacao_exata
#check de_iff ATK.ZeroClasses.Regions.rh_iff_m_pos
#check de_iff ATK.ZeroClasses.Regions.rh_iff_certificado
#check de_iff ATK.ZeroClasses.TetaExpoente.rh_iff_expoente_pi_cima
#check de_iff ATK.ZeroClasses.TetaExpoente.rh_iff_expoente_psi
#check de_iff ATK.ZeroClasses.TetaExpoente.rh_iff_expoente_mertens
#check de_iff ATK.ZeroClasses.Unilateral.rh_iff_psi_le
#check de_iff ATK.ZeroClasses.Unilateral.rh_iff_psi_ge
#check de_iff ATK.ZeroClasses.VonKochRH.rh_iff_psi
#check de_iff ATK.ZeroClasses.Zeta.rh_iff_classes
#check de_iff ATK.ZeroClasses.Zeta.rh_iff_linhas_vazias
#check de_iff ATK.ZeroIncognito.rh_iff_dispersao
#check de_iff ATK.ZerosFora.rh_iff_fora_vazio
#check de_iff ATK.ZetaRetangulo.riemann_iff_ate
#check de_iff ATK.ZetaSimetria.riemann_iff_fim
#check de_iff ATK.ZetaSimetria.riemann_iff_inicio
#check de_iff ATK.ZetaSimetria.riemann_iff_torcao
#check de_iff ATK.ZetaSimetria.riemann_iff_compressao
#check de_iff ATK.ZetaSimetria.riemann_iff_colares

end ATK.HerancaRH

#print axioms ATK.HerancaRH.herdado_DN
#print axioms ATK.HerancaRH.herdado_zeroFora_vazio
#print axioms ATK.HerancaRH.herdado_semZeros_meio
#print axioms ATK.HerancaRH.herdado_li
#print axioms ATK.HerancaRH.herdado_jensen
#print axioms ATK.HerancaRH.herdado_toeplitz_tn
#print axioms ATK.HerancaRH.herdado_dbn
#print axioms ATK.HerancaRH.herdado_psi_um_lado
#print axioms ATK.HerancaRH.herdado_DNσ_taxa
