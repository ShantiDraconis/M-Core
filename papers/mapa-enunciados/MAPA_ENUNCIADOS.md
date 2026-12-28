# Mapa enunciado → Lean → estado no kernel (10 PDFs do M-Core)

Gerado por `papers/mapa-enunciados/gen_mapa.py` no commit `282228a`. Nada foi compilado: os estados vêm dos registros de auditoria já existentes no repositório. Dados completos em `MAPA_ENUNCIADOS.json`.

**Regra de estado (oito estados, nunca NULL).**

- `VERIFIED`: a declaração aparece num registro de auditoria só com os axiomas padrão (propext, Classical.choice, Quot.sound) e o arquivo tem hoje o mesmo sha256 do registro. Definição ou estrutura: `VERIFIED` quando o seu módulo foi compilado nesse registro com o mesmo sha256.
- `VERIFICATION_REQUIRED`: a declaração existe no main, mas o arquivo mudou depois da auditoria, ou só há compilação sem `#print axioms`, ou não há registro.
- `PROOF_REQUIRED`: corpo com `sorry`/`admit`, declarada como `axiom`, ou enunciado sem declaração Lean (o tipo-alvo exato fica na coluna própria).
- `CLOSED_MATH`, `REFUTED`, `OPEN_MATH`, `PARAMETER_UNRESOLVED`, `WITNESS_REQUIRED`: vêm do registro `FINAL_ROOT.json` (certificado do kernel); um `CLOSED_MATH` cujo arquivo mudou depois da auditoria cai para `VERIFICATION_REQUIRED`.
- Um enunciado que cita só a definição do seu alvo (um `def ... : Prop`) não fica `VERIFIED` por isso: o tipo existe, falta o termo.
- O estado de um enunciado é o mais fraco entre as suas declarações. Este mapa não move nada para `CLOSED_MATH`.

Auditoria de referência: `atk-kernel/audits/auditoria_axiomas.tsv` (commit auditado `3abd26b`, 16007 teoremas OK, 912 arquivos selados em `provenance.json`). Fechamento clássico no registro: **0/7**.

## Contagem por estado

| Documento | Páginas | Unidades | OPEN_MATH | PARAMETER_UNRESOLVED | WITNESS_REQUIRED | PROOF_REQUIRED | VERIFICATION_REQUIRED | REFUTED | VERIFIED | CLOSED_MATH |
|---|---|---|---|---|---|---|---|---|---|---|
| 01-final-root | 9 | 43 | 0 | 0 | 0 | 1 | 10 | 0 | 32 | 0 |
| 02-veritas | 9 | 43 | 0 | 0 | 0 | 1 | 33 | 0 | 9 | 0 |
| 03-rh-criteria | 5 | 23 | 0 | 0 | 0 | 0 | 0 | 0 | 23 | 0 |
| 04-livro | 111 | 368 | 5 | 2 | 2 | 34 | 56 | 14 | 245 | 10 |
| 05-solucao-1-rh | 11 | 79 | 0 | 0 | 0 | 7 | 15 | 9 | 43 | 5 |
| 05-solucao-2-pnp | 5 | 19 | 1 | 0 | 0 | 1 | 1 | 0 | 16 | 0 |
| 05-solucao-3-ns | 6 | 21 | 1 | 0 | 0 | 2 | 1 | 0 | 16 | 1 |
| 05-solucao-4-ym | 6 | 18 | 0 | 1 | 0 | 8 | 1 | 0 | 8 | 0 |
| 05-solucao-5-bsd | 5 | 17 | 1 | 0 | 0 | 1 | 1 | 0 | 12 | 2 |
| 05-solucao-6-hodge | 5 | 14 | 0 | 1 | 2 | 0 | 4 | 0 | 7 | 0 |
| 05-solucao-7-beal | 7 | 31 | 0 | 0 | 0 | 3 | 4 | 0 | 22 | 2 |
| **Total** | | **676** | **8** | **4** | **4** | **58** | **126** | **23** | **433** | **20** |

Declarações Lean distintas citadas: 611 (OPEN_MATH 3, PARAMETER_UNRESOLVED 2, WITNESS_REQUIRED 2, PROOF_REQUIRED 22, VERIFICATION_REQUIRED 172, REFUTED 9, VERIFIED 391, CLOSED_MATH 10).

Unidades: *enunciado* = ambiente numerado do PDF (teorema, proposição, lema, definição, obrigação, lacuna, refutação), com o número impresso conferido no PDF; *passo_da_rota* = linha das tabelas de rota geradas do FINAL_ROOT; *citacao_no_texto* = declaração citada fora desses dois.

### O que falta nas unidades `VERIFICATION_REQUIRED`

| Situação | Unidades |
|---|---|
| auditado antes; o arquivo mudou depois | 39 |
| compilado no conteúdo atual (replay de 26/12), falta só `#print axioms` | 38 |
| sem registro de build para o conteúdo atual | 33 |
| compilado no gate com o sha256 atual, sem `#print axioms` | 16 |

## Divergências entre o estado impresso no PDF e o estado de hoje

0 unidades (`CLOSED_FDE` impresso conta como igual a `VERIFIED` com registro `CLOSED_FDE`).

| Unidade | Impresso | Hoje | Declaração | Motivo |
|---|---|---|---|---|

## 01-final-root (9 páginas)

### Enunciados numerados

| Nº | Tipo | Título / texto | Lean | Local | Estado | Tipo-alvo que falta |
|---|---|---|---|---|---|---|
| 3.1 | definition | file \file{lean/MCore/GlobalVerification.lean}: A \emph{proof index} is a pair $I=(\mathrm{Ob}_I,\mathrm{Valid}_I)$ of a type of obligations and a predicate $\mathrm{Valid}_I:\mathrm{Ob}_I\to\mathrm{Prop}$. Put \[ \mathr | `MCore.GlobalVerification.ProofIndex`<br>`MCore.GlobalVerification.VERIFIED`<br>`MCore.GlobalVerification.OPEN` | `lean/MCore/GlobalVerification.lean:5` @`282228a`<br>`lean/MCore/GlobalVerification.lean:10` @`282228a`<br>`lean/MCore/GlobalVerification.lean:11` @`282228a` | **VERIFICATION_REQUIRED** | structure ProofIndex where Obligation : Type; Valid : Obligation → Prop; def VERIFIED (I) := ∀ p, I.Valid p; def OPEN (I) := ∃ p, ¬ I.Valid p (já declarados em lean/MCore/GlobalVerification.lean) |
| 3.2 | proposition | \lean{global\_closure}, \lean{unresolved\_blocks\_verification}: For every proof index $I$, $\mathrm{VERIFIED}(I)\iff\neg\,\mathrm{OPEN}(I)$; and if some $p$ satisfies $\neg\mathrm{Valid}_I(p)$ then $\neg\mathrm{VERIFIED | `MCore.GlobalVerification.global_closure`<br>`MCore.GlobalVerification.unresolved_blocks_verification` | `lean/MCore/GlobalVerification.lean:29` @`282228a`<br>`lean/MCore/GlobalVerification.lean:33` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 4.1 | definition | \lean{VerificationSpec}, \lean{UniversalIndex}, \lean{VERIFIED\_INDEX}: A \emph{specification} $S$ consists of a type $\mathrm{Ob}_S$ of obligations, a map $\mathrm{required}_S$ from a fixed finite set of \emph{lanes} in | `ATK.FinalRootSpec.VerificationSpec`<br>`ATK.FinalRootSpec.UniversalIndex`<br>`ATK.ConvergenceLedger.VERIFIED_INDEX` | `atk-kernel/ATK/FinalRootSpec.lean:41` @`282228a`<br>`atk-kernel/ATK/FinalRootSpec.lean:50` @`282228a`<br>`atk-kernel/ATK/ConvergenceLedger.lean:367` @`282228a` | **VERIFIED** |  |
| 4.2 | proposition | soundness: \lean{terminal\_sound}, \lean{coverage\_sound}, \lean{dependency\_sound}, \lean{missing\_terminal\_blocks}: Let $r\in\mathrm{FINAL\_ROOT}(S)$. Then $\mathrm{stmt}_S(\mathrm{required}_S(\ell))$ holds for every  | `MCore.GlobalVerification.V2.terminal_sound`<br>`MCore.GlobalVerification.V2.coverage_sound`<br>`MCore.GlobalVerification.V2.dependency_sound`<br>`MCore.GlobalVerification.V2.missing_terminal_blocks` | `lean/MCore/GlobalVerification.lean:72` @`282228a`<br>`lean/MCore/GlobalVerification.lean:76` @`282228a`<br>`lean/MCore/GlobalVerification.lean:88` @`282228a`<br>`lean/MCore/GlobalVerification.lean:80` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 4.3 | theorem | inhabitation is exactly the specification: For every specification $S$, \[ \begin{aligned} \mathrm{Nonempty}(\mathrm{FINAL\_ROOT}(S)) \iff{}& \mathrm{complete}_S\wedge\mathrm{faithful}_S\wedge\mathrm{prov}_S\wedge\mathrm | `ATK.FinalRootSpec.final_root_nonempty_iff`<br>`ATK.FinalRootSpec.final_root_real_nonempty_iff` | `atk-kernel/ATK/FinalRootSpec.lean:123` @`282228a`<br>`atk-kernel/ATK/FinalRootSpec.lean:161` @`282228a` | **PROOF_REQUIRED** | theorem final_root_nonempty_iff_spec (S : MCore.GlobalVerification.VerificationSpec) : Nonempty (MCore.GlobalVerification.V2.FINAL_ROOT S) ↔ S.complete ∧ S.faithful ∧ S.provenance ∧ S.empiricalValidation ∧ ∀ p, S.statement p |
| 8.1 | definition | \lean{ATK.ClosureLinks.Outcome}: For a proposition $P$, the type $\mathrm{Outcome}(P)$ has two constructors, $\mathsf{proved}: P\to\mathrm{Outcome}(P)$ and $\mathsf{refuted}: \neg P\to\mathrm{Outcome}(P)$. For a family $ | `ATK.ClosureLinks.Outcome`<br>`TerminalWitness` | `atk-kernel/ATK/ClosureLinks.lean:2` @`282228a`<br>`papers/01-final-root/OutcomeClassical.lean:12` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 8.2 | proposition | \st{VERIFIED}: \begin{enumerate}[label=(\alph*)] \item If $P\,k\to P\,(k+1)$ for all $k<n$ and $P\,0$, then $P\,n$ (\lean{chain\_transfer}). \item If $P\to Q$ and $\neg Q$, then $\neg P$ (\lean{refutation\_backwards}). \ | `ATK.ClosureLinks.chain_transfer`<br>`ATK.ClosureLinks.refutation_backwards`<br>`ATK.ClosureLinks.transferOutcome`<br>`ATK.ClosureLinks.transferTerminal`<br>`ATK.ClosureLinks.exclusive`<br>`ATK.AdaptiveCore.compose` | `atk-kernel/ATK/ClosureLinks.lean:9` @`282228a`<br>`atk-kernel/ATK/ClosureLinks.lean:19` @`282228a`<br>`atk-kernel/ATK/UnifiedPolarity.lean:5` @`282228a`<br>`atk-kernel/ATK/UnifiedPolarity.lean:13` @`282228a`<br>`atk-kernel/ATK/UnifiedPolarity.lean:10` @`282228a`<br>`atk-kernel/ATK/AdaptiveCore.lean:36` @`282228a` | **VERIFIED** |  |
| 8.3 | proposition | residual resolution; \st{VERIFICATION\_REQUIRED} at \sha{282228a}: If $P\leftrightarrow C\wedge R$ and $C$ holds, then $P\leftrightarrow R$ (\lean{residual\_equiv}); hence every $\mathrm{Outcome}(R)$ yields an $\mathrm{O | `ATK.ClosureLinks.residual_equiv`<br>`ATK.ClosureLinks.residualResolution`<br>`ATK.ClosureLinks.conjunctionResolution` | `atk-kernel/ATK/ResidualResolution.lean:6` @`282228a`<br>`atk-kernel/ATK/ResidualResolution.lean:11` @`282228a`<br>`atk-kernel/ATK/ResidualResolution.lean:16` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 8.5 | proposition | \st{VERIFIED} at \sha{ed181b4}: For Hodge and Yang--Mills models $H$, $Y$ and metadata propositions $c,f,pr,e$: \begin{enumerate}[label=(\alph*)] \item $\mathrm{Nonempty}(\lean{FINAL\_ROOT}\,(\lean{SDirect}\,H\,Y\,c\,f\, | `ATK.FinalRootSpec.FINAL_ROOT`<br>`ATK.FinalRootDirect.SDirect`<br>`ATK.ClosedMathReal.ClosedMathRealAlvo`<br>`ATK.FinalRootDirect.direct_nonempty_iff`<br>`ATK.FinalRootDirect.legacy_implies_direct`<br>`ATK.FinalRootDirectV2.Closed`<br>`ATK.FinalRootDirectV2.closed_iff`<br>`ATK.FinalRootDirectV2.refutation_blocks_closure` | `atk-kernel/ATK/FinalRootSpec.lean:61` @`282228a`<br>`atk-kernel/ATK/FinalRootDirect.lean:19` @`282228a`<br>`atk-kernel/ATK/ClosedMathReal.lean:47` @`282228a`<br>`atk-kernel/ATK/FinalRootDirect.lean:35` @`282228a`<br>`atk-kernel/ATK/FinalRootDirect.lean:47` @`282228a`<br>`atk-kernel/ATK/FinalRootDirectV2.lean:20` @`282228a`<br>`atk-kernel/ATK/FinalRootDirectV2.lean:24` @`282228a`<br>`atk-kernel/ATK/FinalRootDirectV2.lean:50` @`282228a` | **VERIFIED** |  |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `MCore.GlobalVerification.V2` | `lean/MCore/GlobalVerification.lean:1` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.FinalRootSpec.Ponto` | `atk-kernel/ATK/FinalRootSpec.lean:65` @`282228a` | VERIFIED |
| `ATK.FinalRoot.Produtores` | `atk-kernel/ATK/FinalRoot.lean:64` @`282228a` | VERIFIED |
| `ATK.BealCompleto.ExclusaoResidualFinal` | `atk-kernel/ATK/BealCompleto.lean:40` @`282228a` | VERIFIED |
| `ATK.FinalRootSpec.produtores_iff` | `atk-kernel/ATK/FinalRootSpec.lean:90` @`282228a` | VERIFIED |
| `ATK.FinalRootSpec.raiz_de_final_root` | `atk-kernel/ATK/FinalRootSpec.lean:117` @`282228a` | VERIFIED |
| `ATK.BridgeReduction.PontesRestantes` | `atk-kernel/ATK/BridgeReduction.lean:74` @`282228a` | VERIFIED |
| `ATK.LigacaoNS.modeloNS` | `atk-kernel/ATK/LigacaoNS.lean:108` @`282228a` | VERIFIED |
| `ATK.ModeloPNP.modeloPNP` | `atk-kernel/ATK/ModeloPNP.lean:306` @`282228a` | VERIFIED |
| `Turing.FinTM2` | Mathlib/Lean core | VERIFIED |
| `ATK.BSDRefinada.modeloCompleto` | `atk-kernel/ATK/BSDRefinada.lean:283` @`282228a` | VERIFIED |
| `ATK.ClosedMathReal.closedMath_real` | `atk-kernel/ATK/ClosedMathReal.lean:82` @`282228a` | VERIFIED |
| `ATK.ClosedMathReal.Lacunas` | `atk-kernel/ATK/ClosedMathReal.lean:52` @`282228a` | VERIFIED |
| `ATK.LigacaoNS.clayA_iff` | `atk-kernel/ATK/LigacaoNS.lean:117` @`282228a` | VERIFIED |
| `ATK.ModeloPNP.fielL2` | `atk-kernel/ATK/ModeloPNP.lean:319` @`282228a` | VERIFIED |
| `ATK.MCNF.NumericFamily` | `atk-kernel/ATK/MCNFFalta.lean:12` @`282228a` | VERIFIED |
| `ATK.Conditional.Riemann.BaezDuarteCriterion` | `atk-kernel/ATK/Conditional/Riemann.lean:49` @`282228a` | VERIFIED |
| `ATK.ObligationsClosed.B1` | `atk-kernel/ATK/ObligationsClosed.lean:19` @`282228a` | VERIFIED |
| `ATK.ObligationsClosed.B3` | `atk-kernel/ATK/ObligationsClosed.lean:30` @`282228a` | VERIFIED |
| `ATK.ObligationsClosed.B4` | `atk-kernel/ATK/ObligationsClosed.lean:25` @`282228a` | VERIFIED |
| `ATK.BohrLandau.TeoremaBohrLandau` | `atk-kernel/ATK/BohrLandau.lean:94` @`282228a` | VERIFIED |
| `ATK.ObligationsClosed.B9` | `atk-kernel/ATK/ObligationsClosed.lean:41` @`282228a` | VERIFIED |
| `ATK.Conditional.Riemann.UniformLogBound` | `atk-kernel/ATK/Conditional/Riemann.lean:53` @`282228a` | VERIFIED |
| `MCore.GlobalVerification` | `lean/MCore/GlobalVerification.lean:1` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.FinalRootSpec` | `atk-kernel/ATK/FinalRootSpec.lean:1` @`282228a` | VERIFIED |
| `ATK.ProofFrontier.split` | `atk-kernel/ATK/ProofFrontier.lean:17` @`282228a` | VERIFIED |
| `ATK.Conditional.Hodge.HodgeConjecture` | `atk-kernel/ATK/Conditional/Hodge.lean:37` @`282228a` | VERIFIED |
| `ATK.Conditional.YangMills.ClayYM` | `atk-kernel/ATK/Conditional/YangMills.lean:43` @`282228a` | VERIFIED |
| `ATK.AxiomaticRoot.witness` | `atk-kernel/ATK/AxiomaticRoot.lean:20` @`282228a` | VERIFIED |
| `ATK.StructuralWitness.equivalence` | `atk-kernel/ATK/StructuralWitness.lean:7` @`282228a` | VERIFIED |
| `Iff.rfl` | Mathlib/Lean core | VERIFIED |
| `MCore.FinalProof.provedCount_eq_zero` | `lean/MCore/FinalProofRegistry.lean:78` @`282228a` | VERIFICATION_REQUIRED |
| `MCore.FinalProof.openMathCount_eq_seven` | `lean/MCore/FinalProofRegistry.lean:81` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ClosureLinks.residual_lower_bound` | `atk-kernel/ATK/ResidualResolution.lean:25` @`282228a` | VERIFICATION_REQUIRED |

## 02-veritas (9 páginas)

### Enunciados numerados

| Nº | Tipo | Título / texto | Lean | Local | Estado | Tipo-alvo que falta |
|---|---|---|---|---|---|---|
| 2.1 | definition | An \emph{evidence vector} is $x=(\mu,\lambda)\in G\times G$ (Lean: \lean{Ev}, fields \lean{pro}, \lean{contra}). Define for $x=(\mu,\lambda)$, $y=(\mu',\lambda')$: \begin{align*} \neg(\mu,\lambda) &= (\lambda,\mu), & &\\ | `ShantiDraconis.Veritas.Ev` | `atk-kernel/ATK/Veritas.lean:62` @`282228a` | **VERIFIED** |  |
| 3.1 | theorem | bilattice laws used in the project: For all $x,y,z$: \begin{enumerate}[label=(\roman*)] \item $\neg\neg x=x$ \hfill\lean{neg\_neg} \item $\neg(x\wedge y)=\neg x\vee\neg y$ and $\neg(x\vee y)=\neg x\wedge\neg y$ \hfill\le | `ShantiDraconis.Veritas.neg_neg`<br>`ShantiDraconis.Veritas.deMorgan_e`<br>`ShantiDraconis.Veritas.deMorgan_ou`<br>`ShantiDraconis.Veritas.neg_consenso`<br>`ShantiDraconis.Veritas.e_comm`<br>`ShantiDraconis.Veritas.e_assoc`<br>`ShantiDraconis.Veritas.absorcao`<br>`ShantiDraconis.Veritas.e_mono_K`<br>`ShantiDraconis.Veritas.neg_antitona_T` | `atk-kernel/ATK/Veritas.lean:142` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:145` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:147` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:150` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:152` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:156` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:160` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:165` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:170` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 4.1 | theorem | \lean{nao\_explode}, \lean{sem\_terceiro\_excluido}: \begin{enumerate}[label=(\alph*)] \item It is not the case that $p\wedge\neg p\in D$ implies $q\in D$ for all $p,q$: take $p=C$ (then $C\wedge\neg C=C\in D$) and $q=F\ | `ShantiDraconis.Veritas.nao_explode`<br>`ShantiDraconis.Veritas.sem_terceiro_excluido` | `atk-kernel/ATK/Veritas.lean:177` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:183` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 4.2 | proposition | The corners $\{V,F,C,N\}$ are closed under $\neg,\wedge,\vee,\otimes,\oplus$, and $D\cap\{V,F,C,N\}=\{V,C\}=\{\mathbf t,\mathbf{both}\}$. Hence the restriction of the semantics to the corners is Belnap's \textsf{FOUR} wi | — | — | **PROOF_REQUIRED** | theorem cantos_fechados : let C := [V, F, Ambos, Nada]; (∀ x ∈ C, neg x ∈ C) ∧ (∀ x ∈ C, ∀ y ∈ C, e x y ∈ C ∧ ou x y ∈ C ∧ consenso x y ∈ C ∧ acumulo x y ∈ C) ∧ (C.filter (designado ·)) = [V, Ambos]  -- em ShantiDraconis.Veritas (papers/02-veritas/Veritas_lote003.lean), decidível por `decide` |
| 5.1 | theorem | \begin{enumerate}[label=(\alph*)] \item $\iota$ is a homomorphism for $\wedge,\vee,\neg$, and $\mathrm{final}\circ\iota=\mathrm{id}$. \hfill\lean{ofBool\_e}, \lean{ofBool\_ou}, \lean{ofBool\_not}, \lean{final\_ofBool} \i | `ShantiDraconis.Veritas.ofBool_e`<br>`ShantiDraconis.Veritas.ofBool_ou`<br>`ShantiDraconis.Veritas.ofBool_not`<br>`ShantiDraconis.Veritas.final_ofBool`<br>`ShantiDraconis.Veritas.final_some`<br>`ShantiDraconis.Veritas.open_closed_convergem`<br>`ShantiDraconis.Veritas.bool_nao_basta` | `atk-kernel/ATK/Veritas.lean:189` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:192` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:195` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:198` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:202` @`282228a`<br>`papers/02-veritas/Veritas_lote003.lean:208` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:208` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 6.1 | theorem | \lean{encontro\_iff}, \lean{encontro\_sem\_booleano}, \lean{eixo\_iff}: $\neg x=x$ if and only if $x\in\{N,I,C\}$, i.e.\ $\mu=\lambda$. For such $x$, $\mathrm{final}(x)$ is undefined. | `ShantiDraconis.Veritas.encontro_iff`<br>`ShantiDraconis.Veritas.encontro_sem_booleano`<br>`ATK.PontoExato.eixo_iff` | `papers/02-veritas/Veritas_lote003.lean:214` @`282228a`<br>`papers/02-veritas/Veritas_lote003.lean:219` @`282228a`<br>`atk-kernel/ATK/PontoExato.lean:55` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 7.1 | theorem | \lean{soma\_100}, \lean{reconstroi}, \lean{v\_ou\_f\_zero}: $\mathrm{true}+\mathrm{false}+\mathrm{coex}+\mathrm{gap}=100$; $\mathrm{true}+\mathrm{coex}=\mu$ and $\mathrm{false}+\mathrm{coex}=\lambda$; and $\mathrm{true}= | `ShantiDraconis.Veritas.Ev100.soma_100`<br>`ShantiDraconis.Veritas.Ev100.reconstroi`<br>`ShantiDraconis.Veritas.Ev100.v_ou_f_zero` | `atk-kernel/ATK/Veritas.lean:272` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:280` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:287` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 8.1 | definition | On $\mathbb Z^2$ (or $\mathbb R^2$) let $F(p,c)=\neg(p,c)-(p,c)=(c-p,\ p-c)$. | `ShantiDraconis.Veritas.atrito` | `papers/02-veritas/Veritas_lote003.lean:533` @`282228a` | **VERIFICATION_REQUIRED** | def atrito (p c : Int) : Int × Int := (c - p, p - c) (já declarada; falta registro de build do arquivo papers/02-veritas/Veritas_lote003.lean) |
| 8.2 | theorem | \lean{atrito\_conserva\_soma}, \lean{atrito\_tensao}, \lean{atrito\_parado\_iff}, \lean{meio\_passo\_no\_eixo}: Write $s=p+c$ and $d=p-c$. Then $F$ has zero component along $s$, its component along $d$ is $-2d$, $F(p,c)= | `ShantiDraconis.Veritas.atrito_conserva_soma`<br>`ShantiDraconis.Veritas.atrito_tensao`<br>`ShantiDraconis.Veritas.atrito_parado_iff`<br>`ShantiDraconis.Veritas.meio_passo_no_eixo` | `papers/02-veritas/Veritas_lote003.lean:536` @`282228a`<br>`papers/02-veritas/Veritas_lote003.lean:540` @`282228a`<br>`papers/02-veritas/Veritas_lote003.lean:544` @`282228a`<br>`papers/02-veritas/Veritas_lote003.lean:548` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 9.1 | theorem | \lean{zero\_div\_zero}, \lean{div\_zero\_polo}, \lean{nao\_trunca}, \lean{zero\_vezes\_infinito}, \lean{infinito\_ne\_zero}: $0/0=\mathrm{indet}(I)$; $a/0=\mathrm{polo}(a)$ for $a\ne0$; $a/0=b/0$ implies $a=b$; with $\in | `ShantiDraconis.Veritas.NumI.zero_div_zero`<br>`ShantiDraconis.Veritas.NumI.div_zero_polo`<br>`ShantiDraconis.Veritas.NumI.nao_trunca`<br>`ShantiDraconis.Veritas.NumI.zero_vezes_infinito`<br>`ShantiDraconis.Veritas.NumI.infinito_ne_zero` | `atk-kernel/ATK/Veritas.lean:328` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:332` @`282228a`<br>`atk-kernel/ATK/Veritas.lean:336` @`282228a`<br>`papers/02-veritas/Veritas_lote003.lean:433` @`282228a`<br>`papers/02-veritas/Veritas_lote003.lean:438` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 9.2 | proposition | \lean{phi\_mul}, \lean{phi\_zero\_div\_zero}, \lean{phi\_zero\_vezes\_infinito}, \lean{phi\_div\_zero}, \lean{phi\_div\_exata}: Let $K$ be a field and define $\varphi:\mathrm{NumI}\,K\to K_\odot$ by $\varphi(\mathrm{val} | `ShantiDraconis.Veritas.phi_mul`<br>`ShantiDraconis.Veritas.phi_zero_div_zero`<br>`ShantiDraconis.Veritas.phi_zero_vezes_infinito`<br>`ShantiDraconis.Veritas.phi_div_zero`<br>`ShantiDraconis.Veritas.phi_div_exata` | `atk-kernel/ATK/VeritasWheel.lean:150` @`282228a`<br>`atk-kernel/ATK/VeritasWheel.lean:173` @`282228a`<br>`atk-kernel/ATK/VeritasWheel.lean:177` @`282228a`<br>`atk-kernel/ATK/VeritasWheel.lean:186` @`282228a`<br>`atk-kernel/ATK/VeritasWheel.lean:190` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 9.3 | theorem | nothing is forgotten: \begin{enumerate}[label=(\alph*)] \item The wheel identifies $1/0$ with $2/0$, while in $\mathrm{NumI}$ they are distinct and have different numerators. \hfill\lean{nada\_esquecido\_polo} \item $\ma | `ShantiDraconis.Veritas.nada_esquecido_polo`<br>`ShantiDraconis.Veritas.nada_esquecido_indet`<br>`ShantiDraconis.Veritas.vetor_indet`<br>`ShantiDraconis.Veritas.nada_esquecido`<br>`ShantiDraconis.Veritas.phi_eq_bot_iff` | `atk-kernel/ATK/VeritasWheel.lean:199` @`282228a`<br>`atk-kernel/ATK/VeritasWheel.lean:207` @`282228a`<br>`atk-kernel/ATK/VeritasWheel.lean:213` @`282228a`<br>`atk-kernel/ATK/VeritasWheel.lean:221` @`282228a`<br>`atk-kernel/ATK/VeritasWheel.lean:227` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 10.1 | theorem | exact points: \begin{enumerate}[label=(\alph*)] \item The point $P(0,1)$ exists, and $(0:\mathbb Z)\ne1$. \item $P(a,b)=P(c,d)$ implies $a=c$ and $b=d$; in particular $P(0,1)\ne P(2,1)$ and $P(0,1)\neq P(\infty,0)$. \ite | `ATK.PontoExato.nucleo_intacto`<br>`ATK.PontoExato.P_inj`<br>`ATK.PontoExato.zeroUm_ne_doisUm`<br>`ATK.PontoExato.zeroUm_ne_infZero`<br>`ATK.PontoExato.sem_leis_nao_resolve`<br>`ATK.PontoExato.diagonal_resolve_eixo`<br>`ATK.PontoExato.zeroUm_nao_resolvido`<br>`ATK.PontoExato.infZero_nao_resolvido`<br>`ATK.PontoExato.resolve_monotono` | `atk-kernel/ATK/PontoExato.lean:44` @`282228a`<br>`atk-kernel/ATK/PontoExato.lean:47` @`282228a`<br>`atk-kernel/ATK/PontoExato.lean:39` @`282228a`<br>`atk-kernel/ATK/PontoExato.lean:41` @`282228a`<br>`atk-kernel/ATK/PontoExato.lean:72` @`282228a`<br>`atk-kernel/ATK/PontoExato.lean:77` @`282228a`<br>`atk-kernel/ATK/PontoExato.lean:83` @`282228a`<br>`atk-kernel/ATK/PontoExato.lean:81` @`282228a`<br>`atk-kernel/ATK/PontoExato.lean:86` @`282228a` | **VERIFIED** | itens (a)–(e) já declarados em atk-kernel/ATK/PontoExato.lean |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `ShantiDraconis.Veritas.Wheel.zero` | `atk-kernel/ATK/VeritasWheel.lean:77` @`282228a` | VERIFIED |
| `ATK.ATKIAlgebra.um` | `atk-kernel/ATK/ATKIAlgebra.lean:41` @`282228a` | VERIFIED |
| `ShantiDraconis.Veritas.Ambos` | `atk-kernel/ATK/Veritas.lean:72` @`282228a` | VERIFIED |
| `ShantiDraconis.Veritas.Nada` | `atk-kernel/ATK/Veritas.lean:74` @`282228a` | VERIFIED |
| `ShantiDraconis.Veritas.eixo_fechado_neg` | `papers/02-veritas/Veritas_lote003.lean:392` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.eixo_fechado_conhecimento` | `papers/02-veritas/Veritas_lote003.lean:397` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.eixo_cadeia` | `papers/02-veritas/Veritas_lote003.lean:403` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.nascem_V_e_F` | `papers/02-veritas/Veritas_lote003.lean:407` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.indeterminados_distintos` | `atk-kernel/ATK/Veritas.lean:218` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.tres_classes_de_tres` | `atk-kernel/ATK/Veritas.lean:241` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.neg_e_i_vezes_conjugado` | `papers/02-veritas/Veritas_lote003.lean:480` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.eixo_e_reta_re_im` | `papers/02-veritas/Veritas_lote003.lean:485` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.troca_inverte_intervalo` | `papers/02-veritas/Veritas_lote003.lean:499` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.cone_de_luz_iff` | `papers/02-veritas/Veritas_lote003.lean:503` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.eixo_e_cone_de_luz` | `papers/02-veritas/Veritas_lote003.lean:520` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.lados_do_cone` | `papers/02-veritas/Veritas_lote003.lean:524` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.Ev100` | `atk-kernel/ATK/Veritas.lean:250` @`282228a` | VERIFIED |
| `ShantiDraconis.Veritas.eixo_por_soma` | `papers/02-veritas/Veritas_lote003.lean:555` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.Wheel.equiv_refl` | `atk-kernel/ATK/VeritasWheel.lean:80` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.Wheel.equiv_symm` | `atk-kernel/ATK/VeritasWheel.lean:82` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.Wheel.equiv_trans` | `atk-kernel/ATK/VeritasWheel.lean:89` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.Wheel.wheel_zero_vezes_infinito` | `atk-kernel/ATK/VeritasWheel.lean:121` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.phi_mesmo_valor` | `atk-kernel/ATK/VeritasWheel.lean:181` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.Wheel.wheel_zero_ne_one` | `atk-kernel/ATK/VeritasWheel.lean:124` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.Wheel.wheel_inf_ne_zero` | `atk-kernel/ATK/VeritasWheel.lean:129` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.Wheel.inf` | `atk-kernel/ATK/VeritasWheel.lean:76` @`282228a` | VERIFIED |
| `ShantiDraconis.Veritas.R111_nada_e_tudo_em_I` | `papers/02-veritas/Veritas_lote003.lean:374` @`282228a` | VERIFICATION_REQUIRED |
| `ShantiDraconis.Veritas.R111_forma1_refutada` | `papers/02-veritas/Veritas_lote003.lean:379` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.FinalRootSpec.FINAL_ROOT` | `atk-kernel/ATK/FinalRootSpec.lean:61` @`282228a` | VERIFIED |
| `ShantiDraconis.Veritas.qubit_V_F_I` | `papers/02-veritas/Veritas_lote003.lean:447` @`282228a` | VERIFICATION_REQUIRED |

## 03-rh-criteria (5 páginas)

### Enunciados numerados

| Nº | Tipo | Título / texto | Lean | Local | Estado | Tipo-alvo que falta |
|---|---|---|---|---|---|---|
| 2.1 | theorem | \lean{ATK.BaezDuarteBridge.baezDuarteCriterion}, \st{VERIFIED}: If $D_N\to0$ then \lean{RiemannHypothesis}. | `ATK.BaezDuarteBridge.baezDuarteCriterion`<br>`RiemannHypothesis` | `atk-kernel/ATK/BaezDuarteBridge.lean:370` @`282228a`<br>Mathlib/Lean core | **VERIFIED** |  |
| 3.1 | theorem | \lean{ATK.NecessidadeRH.necessidade}, \lean{rh\_iff\_DN}, \lean{rh\_iff\_iInf\_DN}, \st{VERIFIED}: \lean{RiemannHypothesis} implies $D_N\to0$. Consequently \[ \mathrm{RH}\iff D_N\to0\iff \inf_N D_N=0 . \] | `ATK.NecessidadeRH.necessidade`<br>`ATK.NecessidadeRH.rh_iff_DN`<br>`ATK.NecessidadeRH.rh_iff_iInf_DN`<br>`RiemannHypothesis` | `atk-kernel/ATK/NecessidadeRH.lean:385` @`282228a`<br>`atk-kernel/ATK/NecessidadeRH.lean:396` @`282228a`<br>`atk-kernel/ATK/NecessidadeRH.lean:400` @`282228a`<br>Mathlib/Lean core | **VERIFIED** |  |
| 4.1 | theorem | \lean{ATK.BLProva.bohrLandau} = \lean{ObligationsClosed.B9}, \st{VERIFIED}: For every $\delta>0$ there is $C$ such that for all $T\ge2$ the number of non-trivial zeros $\rho$ with $\operatorname{Re}\rho>\tfrac12+\delta$  | `ATK.BLProva.bohrLandau`<br>`ATK.ObligationsClosed.B9` | `atk-kernel/ATK/BLProva.lean:339` @`282228a`<br>`atk-kernel/ATK/ObligationsClosed.lean:41` @`282228a` | **VERIFIED** |  |
| 5.1 | theorem | \st{VERIFIED}: \begin{enumerate}[label=(\alph*)] \item (B3, \lean{ObligationsClosed.B3} via \lean{NSCriterio.criterio}) In the model \lean{LigacaoNS.modeloNS} (divergence-free Schwartz data on $\mathbb R^3$, $\nu>0$): if | `ATK.ObligationsClosed.B3`<br>`ATK.NSCriterio.criterio`<br>`ATK.LigacaoNS.modeloNS`<br>`ATK.LigacaoNS.clayA_iff`<br>`ATK.ObligationsClosed.B4`<br>`ATK.CookLevinNP.cookLevin`<br>`ATK.ModeloPNP.modeloPNP`<br>`Turing.FinTM2`<br>`ATK.ModeloPNP.fielL2` | `atk-kernel/ATK/ObligationsClosed.lean:30` @`282228a`<br>`atk-kernel/ATK/NSCriterio.lean:228` @`282228a`<br>`atk-kernel/ATK/LigacaoNS.lean:108` @`282228a`<br>`atk-kernel/ATK/LigacaoNS.lean:117` @`282228a`<br>`atk-kernel/ATK/ObligationsClosed.lean:25` @`282228a`<br>`atk-kernel/ATK/CookLevinNP.lean:701` @`282228a`<br>`atk-kernel/ATK/ModeloPNP.lean:306` @`282228a`<br>Mathlib/Lean core<br>`atk-kernel/ATK/ModeloPNP.lean:319` @`282228a` | **VERIFIED** |  |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `ATK.BaezDuarteBridge.integrable_res_sq` | `atk-kernel/ATK/BaezDuarteBridge.lean:61` @`282228a` | VERIFIED |
| `ATK.MellinRho.mellin_rho_eq_zero` | `atk-kernel/ATK/MellinRho.lean:125` @`282228a` | VERIFIED |
| `ATK.BaezDuarteBridge.hasMellin_chi` | `atk-kernel/ATK/BaezDuarteBridge.lean:42` @`282228a` | VERIFIED |
| `ATK.BaezDuarteBridge.mellin_res` | `atk-kernel/ATK/BaezDuarteBridge.lean:65` @`282228a` | VERIFIED |
| `ATK.BaezDuarteBridge.tailS_sq_le` | `atk-kernel/ATK/BaezDuarteBridge.lean:149` @`282228a` | VERIFIED |
| `ATK.BaezDuarteBridge.key_ineq` | `atk-kernel/ATK/BaezDuarteBridge.lean:229` @`282228a` | VERIFIED |
| `ATK.BaezDuarteBridge.zeta_ne_zero_strip` | `atk-kernel/ATK/BaezDuarteBridge.lean:265` @`282228a` | VERIFIED |
| `ATK.BaezDuarteBridge.riemannHypothesis_of_strip` | `atk-kernel/ATK/BaezDuarteBridge.lean:306` @`282228a` | VERIFIED |
| `ATK.PerronSuave.norm_AN_sub_le` | `atk-kernel/ATK/PerronSuave.lean:818` @`282228a` | VERIFIED |
| `ATK.RHLogZeta.norm_zeta_le_RH` | `atk-kernel/ATK/RHLogZeta.lean:565` @`282228a` | VERIFIED |
| `ATK.RazaoZeta.norm_razao_le` | `atk-kernel/ATK/RazaoZeta.lean:229` @`282228a` | VERIFIED |
| `ATK.NecessidadeRH.iInf_DN_le_J_RH` | `atk-kernel/ATK/NecessidadeRH.lean:198` @`282228a` | VERIFIED |
| `ATK.NecessidadeRH.tendsto_J_RH` | `atk-kernel/ATK/NecessidadeRH.lean:328` @`282228a` | VERIFIED |
| `ATK.Conditional.Riemann.UniformLogBound` | `atk-kernel/ATK/Conditional/Riemann.lean:53` @`282228a` | VERIFIED |
| `ATK.BaezDuarteBridge.riemann_of_uniformLogBound` | `atk-kernel/ATK/BaezDuarteBridge.lean:384` @`282228a` | VERIFIED |
| `ATK.BohrLandau.simetria_contagem` | `atk-kernel/ATK/BohrLandau.lean:87` @`282228a` | VERIFIED |
| `ATK.BaezDuarteBridge.riemann_of_iInf_zero` | `atk-kernel/ATK/BaezDuarteBridge.lean:374` @`282228a` | VERIFIED |
| `ATK.ForaDaLinha.riemann_iff_vazio` | `atk-kernel/ATK/ForaDaLinha.lean:37` @`282228a` | VERIFIED |
| `ATK.NecessidadeRH.bdDistSq_iff_rh` | `atk-kernel/ATK/NecessidadeRH.lean:405` @`282228a` | VERIFIED |

## 04-livro (111 páginas)

### Enunciados numerados

| Nº | Tipo | Título / texto | Lean | Local | Estado | Tipo-alvo que falta |
|---|---|---|---|---|---|---|
| 1.1 | teorema | Se um registro de $P$ está em \st{CLOSED_MATH} ou \st{VERIFIED}, então $P$. Se está em \st{REFUTED}, então $\neg P$. | `ATK.ConvergenceLedger.Ledger.sound`<br>`ATK.ConvergenceLedger.Ledger.refuted` | `atk-kernel/ATK/ConvergenceLedger.lean:143` @`282228a`<br>`atk-kernel/ATK/ConvergenceLedger.lean:149` @`282228a` | **VERIFIED** |  |
| 1.2 | teorema | Existe um registro de \texttt{False} no estado \st{CONVERGING}, e nenhum registro de \texttt{False} está em \st{CLOSED_MATH} ou \st{VERIFIED}. Logo convergência observada não implica fechamento. | `ATK.ConvergenceLedger.converging_never_closes` | `atk-kernel/ATK/ConvergenceLedger.lean:161` @`282228a` | **VERIFIED** |  |
| 1.3 | teorema | Exclusividade: No kernel clássico, os dois lados de uma mesma $P$ nunca fecham juntos: de $P$ e $\neg P$ segue \texttt{False}. | `ATK.ConvergenceLedger.exclusividade` | `atk-kernel/ATK/ConvergenceLedger.lean:68` @`282228a` | **VERIFIED** |  |
| 1.4 | teorema | Para toda proposição $P$, o tipo \D{ATK.ClosureLinks.Outcome}~$P$ (prova ou refutação) é habitado. | `ATK.ConvergenceLedger.outcome_trivial_classically`<br>`ATK.ClosureLinks.Outcome` | `atk-kernel/ATK/ConvergenceLedger.lean:91` @`282228a`<br>`atk-kernel/ATK/ClosureLinks.lean:2` @`282228a` | **VERIFIED** |  |
| 1.5 | teorema | Com o lado escolhido por \D{Classical.em} (\D{ATK.ConvergenceLedger.classicalSide}), toda proposição ``fecha'' do seu próprio lado. | `ATK.ConvergenceLedger.classicalSide_closes`<br>`Classical.em`<br>`ATK.ConvergenceLedger.classicalSide` | `atk-kernel/ATK/ConvergenceLedger.lean:102` @`282228a`<br>Mathlib/Lean core<br>`atk-kernel/ATK/ConvergenceLedger.lean:98` @`282228a` | **VERIFIED** |  |
| 1.6 | teorema | O tipo $\prod_{i<7}(P_i\oplus\neg P_i)$ é habitado classicamente para quaisquer sete proposições, em particular para os sete enunciados fiéis. | `MCore.Terminal.final_root_sete_classico`<br>`ATK.ConvergenceLedger.w7_trivial_classically` | `atk-kernel/ATK/TerminalObligationAudit.lean:100` @`282228a`<br>`atk-kernel/ATK/ConvergenceLedger.lean:424` @`282228a` | **VERIFIED** |  |
| 1.7 | teorema | Para uma especificação $S$ com lados fixados, $\mathrm{FINAL\_ROOT}(S)$ é habitado se e só se cada obrigação $p$ tem o lado $S.\mathrm{side}(p)$ fechado. | `ATK.ConvergenceLedger.final_root_nonempty_iff` | `atk-kernel/ATK/ConvergenceLedger.lean:380` @`282228a` | **VERIFIED** |  |
| 1.8 | teorema | Nenhuma das sete obrigações está em \st{CLOSED_MATH}. Seis dos sete enunciados são fiéis sem dados externos; Hodge depende das construções \D{ATK.HodgeOficial.ConstrucoesHodge}. | `MCore.Terminal.nenhuma_fechada`<br>`MCore.Terminal.seis_fieis`<br>`ATK.HodgeOficial.ConstrucoesHodge` | `atk-kernel/ATK/TerminalObligationAudit.lean:90` @`282228a`<br>`atk-kernel/ATK/TerminalObligationAudit.lean:95` @`282228a`<br>`atk-kernel/ATK/HodgeOficial.lean:88` @`282228a` | **VERIFIED** |  |
| 2.1 | teorema | Num conflito, $\neg(H_1\wedge H_2)$. | `ATK.Coexistence.Conflict.incompat` | `atk-kernel/ATK/Coexistence.lean:49` @`282228a` | **VERIFIED** |  |
| 2.2 | teorema | Se $A(\theta)\to P(\theta)$ e $B(\theta)\to\neg P(\theta)$ para todo $\theta$, as regiões $\{A\}$ e $\{B\}$ são disjuntas. Se além disso o resíduo $\{\theta:\neg A(\theta)\wedge\neg B(\theta)\}$ é vazio, então $\{A\}$ é  | `ATK.Coexistence.regioes_disjuntas`<br>`ATK.Coexistence.fronteira_de_residuo_vazio`<br>`ATK.ConvergenceLedger.Frontier` | `atk-kernel/ATK/Coexistence.lean:91` @`282228a`<br>`atk-kernel/ATK/Coexistence.lean:103` @`282228a`<br>`atk-kernel/ATK/ConvergenceLedger.lean:257` @`282228a` | **VERIFIED** |  |
| 2.3 | teorema | Coexistência fundamentada: Num objeto unificado, as hipóteses residuais são incompatíveis: $\neg(H^+\wedge H^-)$. | `ATK.Coexistence.UnifiedTheorem.residuo_incompativel` | `atk-kernel/ATK/Coexistence.lean:144` @`282228a` | **VERIFIED** |  |
| 2.5 | teorema | Não explosão: $\{p,\neg p\}\not\models q$ em FDE. Mais geralmente, a teoria terminal formada pelos ramos certificados de $n$ obrigações, mesmo com os dois ramos de cada uma, não acarreta o átomo $n$. | `ATK.ConvergenceLedger.no_explosion`<br>`ATK.ConvergenceLedger.terminal_nontrivial` | `atk-kernel/ATK/ConvergenceLedger.lean:312` @`282228a`<br>`atk-kernel/ATK/ConvergenceLedger.lean:331` @`282228a` | **VERIFIED** |  |
| 2.6 | definicao | $\mathrm{CLOSED\_FDE}(S,n)$ é uma testemunha de $\mathrm{FINAL\_ROOT\_MATH}(S)$ junto com a não trivialidade da teoria terminal FDE com os $n$ componentes em $(1,1)$. | `ATK.FDEClosure.CLOSED_FDE` | `atk-kernel/ATK/FDEClosure.lean:36` @`282228a` | **VERIFIED** |  |
| 2.7 | teorema | \st{CLOSED_FDE}: Há um termo de $\mathrm{CLOSED\_FDE}(\mathtt{specSeteParcial},2)$: RH e Beal fecham na camada FDE. | `ATK.FDEClosure.closedFDE_RH_Beal` | `atk-kernel/ATK/FDEClosure.lean:41` @`282228a` | **VERIFIED** |  |
| 2.8 | teorema | $\mathrm{CLOSED\_FDE}$ vale para a especificação de um componente com enunciado \texttt{False} e também para a de enunciado \texttt{True}. Em geral, \D{ATK.FDEClosure.closedFDE_qualquer} dá $\mathrm{CLOSED\_FDE}$ para qu | `ATK.FDEClosure.closed_fde_nao_decide`<br>`ATK.FDEClosure.closedFDE_qualquer` | `atk-kernel/ATK/FDEClosure.lean:57` @`282228a`<br>`atk-kernel/ATK/FDEClosure.lean:52` @`282228a` | **VERIFIED** |  |
| 3.1 | teorema | As pontes restantes (\D{ATK.FinalRoot.PontesRestantes}: Fermat--Wiles, Darmon--Merel, critério de Leray/Beale--Kato--Majda, Cook--Levin, casos de Lefschetz, Gross--Zagier--Kolyvagin, reconstrução de Osterwalder--Schrader | `ATK.FinalRoot.raiz_de_produtores`<br>`ATK.FinalRoot.PontesRestantes`<br>`ATK.FinalRoot.Produtores` | `atk-kernel/ATK/FinalRoot.lean:82` @`282228a`<br>`atk-kernel/ATK/FinalRoot.lean:47` @`282228a`<br>`atk-kernel/ATK/FinalRoot.lean:64` @`282228a` | **VERIFIED** |  |
| 3.2 | teorema | Sem atalho: A raiz implica os dois produtores fiéis (nenhum zero fora da linha; o residual final de Beal) \emph{sem nenhuma ponte}. Logo não existe caminho para a raiz que evite a parte aberta. | `ATK.FinalRoot.produtores_fieis_de_raiz` | `atk-kernel/ATK/FinalRoot.lean:95` @`282228a` | **VERIFIED** |  |
| 3.3 | teorema | Não existe elo estritamente mais fraco: Se o certificado $C$ está provado e $C\wedge G\to P$, então $G\to P$: o elo $G$ nunca é estritamente mais fraco que $P$. Se além disso $P\to G$ (o elo é um resíduo de $P$), então $ | `ATK.MapaLacunas.elo_implica`<br>`ATK.MapaLacunas.elo_residual_equivalente`<br>`ATK.MapaLacunas.sem_elo_estritamente_mais_fraco` | `atk-kernel/ATK/MapaLacunas.lean:26` @`282228a`<br>`atk-kernel/ATK/MapaLacunas.lean:30` @`282228a`<br>`atk-kernel/ATK/MapaLacunas.lean:34` @`282228a` | **VERIFIED** |  |
| 3.4 | teorema | O enunciado paramétrico de Navier--Stokes é verdadeiro num modelo e falso noutro; o mesmo vale para $P\ne NP$ paramétrico. | `ATK.FinalRoot.ns_depende_do_modelo`<br>`ATK.FinalRoot.pnp_depende_do_modelo` | `atk-kernel/ATK/FinalRoot.lean:139` @`282228a`<br>`atk-kernel/ATK/FinalRoot.lean:151` @`282228a` | **VERIFIED** |  |
| 4.1 | teorema | Beal é $\Pi^0_1$ no kernel: A caixa decidível \D{ATK.ObligationChains.caixaDec}~$B$ equivale a \D{ATK.UnifiedObligations.bealCaixa}~$B$; logo Beal $\iff\forall B,\ \mathtt{caixaDec}\ B$ com \texttt{caixaDec} decidível, i | `ATK.LogicaClassica.caixaDec_iff`<br>`ATK.LogicaClassica.beal_pi01`<br>`ATK.ObligationChains.caixaDec`<br>`ATK.UnifiedObligations.bealCaixa`<br>`ATK.LogicaClassica.Pi01` | `atk-kernel/ATK/LogicaClassica.lean:53` @`282228a`<br>`atk-kernel/ATK/LogicaClassica.lean:68` @`282228a`<br>`atk-kernel/ATK/ObligationChains.lean:109` @`282228a`<br>`atk-kernel/ATK/UnifiedObligations.lean:103` @`282228a`<br>`atk-kernel/ATK/LogicaClassica.lean:36` @`282228a` | **VERIFIED** |  |
| 4.2 | obrigacao | Provar \D{ATK.LogicaClassica.RH_Pi01}, isto é, uma forma $\Pi^0_1$ de RH (por exemplo o critério de Lagarias ou o de Robin) a partir de \D{RiemannHypothesis} da Mathlib, sem prova externa. Isto daria a RH uma \D{ATK.Conv | `ATK.LogicaClassica.RH_Pi01`<br>`RiemannHypothesis`<br>`ATK.ConvergenceLedger.PiOneRoute` | `atk-kernel/ATK/LogicaClassica.lean:77` @`282228a`<br>Mathlib/Lean core<br>`atk-kernel/ATK/ConvergenceLedger.lean:218` @`282228a` | **PROOF_REQUIRED** | o tipo-alvo já está no kernel (ATK.LogicaClassica.RH_Pi01, RiemannHypothesis, ATK.ConvergenceLedger.PiOneRoute); falta um termo que o habite |
| 4.3 | obrigacao | Provar no kernel que \D{ATK.LigacaoPNP.PneNP} equivale a uma sentença $\Pi^0_2$ sobre códigos de máquinas \texttt{FinTM2}.\estado{PROOF_REQUIRED} | `ATK.LigacaoPNP.PneNP` | `atk-kernel/ATK/LigacaoPNP.lean:65` @`282228a` | **PROOF_REQUIRED** | o tipo-alvo já está no kernel (ATK.LigacaoPNP.PneNP); falta um termo que o habite |
| 4.4 | metateorema | $\Sigma^0_1$-completude formalizada: Para toda sentença $\Sigma^0_1$ $\sigma$, $\PA\vdash\sigma\to\Prov_T(\ulcorner\sigma\urcorner)$. Em particular, toda sentença $\Sigma^0_1$ verdadeira é provável em $T$. | — | — | **PROOF_REQUIRED** | theorem sigma1_completude (T : ArithTheory) [T.ExtendsPA] [T.Representable] : ∀ σ : Sentence ℒₒᵣ, σ.IsSigma1 → PA ⊢ (σ ⟹ Prov T ⌜σ⌝)  -- faltam na Mathlib @56a0058 e no M-Core: ArithTheory, a hierarquia aritmética de sentenças, numeração de Gödel e o predicado Prov representável |
| 4.5 | metateorema | Independência de um $\Pi^0_1$ implica verdade: Seja $\varphi$ uma sentença $\Pi^0_1$. Então $\PA\vdash\neg\Prov_T(\ulcorner\neg\varphi\urcorner)\to\varphi$. Logo: se $\varphi$ não é refutável em $T$, então $\varphi$ é ve | — | — | **PROOF_REQUIRED** | theorem pi1_independente_verdadeiro (T : ArithTheory) [T.ExtendsPA] (φ : Sentence ℒₒᵣ) (hφ : φ.IsPi1) : PA ⊢ (∼ Prov T ⌜∼φ⌝ ⟹ φ)  -- mesmos objetos ausentes de 4.4; segue de 4.4 aplicado a ∼φ |
| 4.6 | metateorema | Gödel, segundo teorema de incompletude: Se $T$ é consistente, $T\nvdash\Con(T)$. | — | — | **PROOF_REQUIRED** | theorem goedel2 (T : ArithTheory) [T.ExtendsPA] [T.Representable] : T.Consistent → ¬ (T ⊢ Con T)  -- objetos ausentes como em 4.4; pode ficar como hipótese explícita (Obrigação 4.8), nunca como axiom |
| 4.7 | metateorema | Nenhuma teoria prova que algo lhe é inalcançável: Se $T$ é consistente, então para nenhuma sentença $\psi$ vale $T\vdash\neg\Prov_T(\ulcorner\psi\urcorner)$. | — | — | **PROOF_REQUIRED** | theorem nenhuma_teoria_prova_inalcancavel (T : ArithTheory) [T.ExtendsPA] [T.Representable] : T.Consistent → ∀ ψ, ¬ (T ⊢ ∼ Prov T ⌜ψ⌝)  -- consequência de 4.6 (ψ := ⊥ dá Con T) |
| 4.8 | obrigacao | Formalizar, dentro do M-Core e sem prova externa, uma aritmética de primeira ordem com um predicado de prova representável e os Metateoremas~\ref{mt:sigma1} e~\ref{mt:pi1} para essa aritmética. O segundo teorema de incom | — | — | **PROOF_REQUIRED** | termos de sigma1_completude e pi1_independente_verdadeiro (4.4, 4.5) para uma aritmética de primeira ordem definida dentro do M-Core, sem prova externa; goedel2 como hipótese explícita |
| 4.9 | obrigacao | Classificar no kernel a forma lógica de BSD, NS, YM e Hodge, ao menos dando a forma projetiva de cada enunciado fiel e verificando que fica em $\Sigma^1_2\cup\Pi^1_2$.\estado{OPEN_MATH} | — | — | **OPEN_MATH** | para cada P ∈ {BSD, NS (A), YM, Hodge} fiel: ∃ φ : ProjectiveFormula, φ ∈ Σ¹₂ ∪ Π¹₂ ∧ (P ↔ ⟦φ⟧)  -- falta uma codificação da hierarquia projetiva no M-Core/Mathlib e, para YM e Hodge, enunciados fiéis (L5, L3) |
| 5.1 | teorema | $P\iff L=t$. Uma majorante que tende a $t$ prova $P$; uma margem uniforme $a_n\ge t+\varepsilon$, com $\varepsilon>0$, refuta $P$. | `ATK.ConvergenceLedger.UnifiedRoute.iff_exact`<br>`ATK.ConvergenceLedger.UnifiedRoute.prova_of_squeeze`<br>`ATK.ConvergenceLedger.UnifiedRoute.refutacao_of_gap` | `atk-kernel/ATK/ConvergenceLedger.lean:192` @`282228a`<br>`atk-kernel/ATK/ConvergenceLedger.lean:201` @`282228a`<br>`atk-kernel/ATK/ConvergenceLedger.lean:207` @`282228a` | **VERIFIED** |  |
| 5.3 | teorema | Num grupo aditivo linearmente ordenado, $P(A)=P(B)$ e $T(A)<T(B)$ implicam $A<B$; projeções iguais com caudas diferentes dão valores diferentes. | `ATK.TruncamentoCauda.cauda_decide`<br>`ATK.TruncamentoCauda.projecao_nao_injetiva` | `atk-kernel/ATK/TruncamentoCauda.lean:37` @`282228a`<br>`atk-kernel/ATK/TruncamentoCauda.lean:43` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 5.4 | teorema | Modelo hiper-real da Mathlib: $1-\varepsilon<1<1+\varepsilon$ nos hiper-reais, e os três têm parte padrão $1$. | `ATK.TruncamentoCauda.tres_com_parte_padrao_um`<br>`ATK.TruncamentoCauda.stdPart_um_mais_eps`<br>`ATK.TruncamentoCauda.um_lt_um_mais_eps` | `atk-kernel/ATK/TruncamentoCauda.lean:72` @`282228a`<br>`atk-kernel/ATK/TruncamentoCauda.lean:65` @`282228a`<br>`atk-kernel/ATK/TruncamentoCauda.lean:57` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 5.5 | teorema | Nos reais, $1+10^{-N}\to1$: a desigualdade estrita de cada estágio não passa ao limite. Em $\Nat$ não há cauda. | `ATK.TruncamentoCauda.tendsto_um_mais_dez_pow`<br>`ATK.TruncamentoCauda.estrita_nao_passa_ao_limite`<br>`ATK.TruncamentoCauda.nat_sem_cauda` | `atk-kernel/ATK/TruncamentoCauda.lean:83` @`282228a`<br>`atk-kernel/ATK/TruncamentoCauda.lean:91` @`282228a`<br>`atk-kernel/ATK/TruncamentoCauda.lean:100` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 6.1 | teorema | Nyman--Beurling--Báez-Duarte: Seja $D_N=\inf_{c\in\mathbb R^N}\int_0^\infty\bigl(\chi(t)-\sum_{k\le N}c_k\{1/(kt)\}\bigr)^2dt$. Então $\RH\iff D_N\to0\iff\inf_N D_N=0$. | `ATK.NecessidadeRH.rh_iff_iInf_DN`<br>`ATK.NecessidadeRH.rh_iff_DN`<br>`ATK.BaezDuarteBridge.baezDuarteCriterion`<br>`ATK.NecessidadeRH.necessidade` | `atk-kernel/ATK/NecessidadeRH.lean:400` @`282228a`<br>`atk-kernel/ATK/NecessidadeRH.lean:396` @`282228a`<br>`atk-kernel/ATK/BaezDuarteBridge.lean:370` @`282228a`<br>`atk-kernel/ATK/NecessidadeRH.lean:385` @`282228a` | **VERIFIED** |  |
| 6.2 | teorema | $\RH\iff D_\infty=0$ e $\neg\RH\iff D_\infty>0$, onde $D_\infty=\inf_N D_N$ e $D_N\to D_\infty$ (\D{ATK.RiemannConcrete.DN_tendsto_iInf}). | `ATK.UnifiedObligations.rh_unificada`<br>`ATK.UnifiedObligations.nao_rh_unificada`<br>`ATK.RiemannConcrete.DN_tendsto_iInf` | `atk-kernel/ATK/UnifiedObligations.lean:52` @`282228a`<br>`atk-kernel/ATK/UnifiedObligations.lean:55` @`282228a`<br>`atk-kernel/ATK/RiemannConcrete.lean:70` @`282228a` | **VERIFIED** |  |
| 6.3 | teorema | $\RH\iff$ o tipo \D{ATK.ForaDaLinha.ZeroFora} dos zeros não triviais fora da reta crítica é vazio. | `ATK.ForaDaLinha.riemann_iff_vazio`<br>`ATK.ForaDaLinha.ZeroFora` | `atk-kernel/ATK/ForaDaLinha.lean:37` @`282228a`<br>`atk-kernel/ATK/ForaDaLinha.lean:34` @`282228a` | **VERIFIED** |  |
| 6.4 | teorema | Pólya--Edrei para $\Xi$: Seja $a_n=(-1)^n d_{2n}$, com $d_k$ os coeficientes de Taylor de $g(z)=\xi(\tfrac12+iz)$ (\D{ATK.XiTP.aXi}). Então $\RH$ equivale a: a matriz de Toeplitz $T(a_n)$ é totalmente não negativa; todos | `ATK.XiCresc.rh_iff_tn`<br>`ATK.XiCresc.rh_iff_menores`<br>`ATK.XiCresc.rh_iff_genero0`<br>`ATK.XiTP.aXi`<br>`ATK.XiTP.rh_de_tn`<br>`ATK.Edrei.edrei_inteira`<br>`ATK.XiCresc.tn_de_rh`<br>`ATK.XiCresc.crescimento_B`<br>`ATK.Hadamard.hadamard_tn` | `atk-kernel/ATK/XiCrescimento.lean:338` @`282228a`<br>`atk-kernel/ATK/XiCrescimento.lean:341` @`282228a`<br>`atk-kernel/ATK/XiCrescimento.lean:350` @`282228a`<br>`atk-kernel/ATK/XiTP.lean:166` @`282228a`<br>`atk-kernel/ATK/XiTP.lean:210` @`282228a`<br>`atk-kernel/ATK/EdreiInteira.lean:548` @`282228a`<br>`atk-kernel/ATK/XiCrescimento.lean:333` @`282228a`<br>`atk-kernel/ATK/XiCrescimento.lean:295` @`282228a`<br>`atk-kernel/ATK/HadamardGenero0.lean:931` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 7.1 | teorema | Cada uma das seguintes implica RH: $\inf_ND_N=0$; a cota uniforme $D_N\le K/\log(N+2)$ (\D{ATK.Conditional.Riemann.UniformLogBound}); uma contração geométrica $D_{2N}\le qD_N$ com $q<1$ a partir de algum $N_0$. Além diss | `ATK.FinalRoot.rotas_RH`<br>`ATK.Conditional.Riemann.UniformLogBound`<br>`ATK.ForaDaLinha.ZeroFora` | `atk-kernel/ATK/FinalRoot.lean:124` @`282228a`<br>`atk-kernel/ATK/Conditional/Riemann.lean:53` @`282228a`<br>`atk-kernel/ATK/ForaDaLinha.lean:34` @`282228a` | **VERIFIED** |  |
| 7.2 | teorema | condicional: Sob o piso logarítmico \D{ATK.ContracaoDN.PisoLog} ($D_N\ge c/\log(N+2)$ a partir de algum $N_1$; registrado no repositório como resultado publicado, com referência a Báez-Duarte, Balazard, Landreau e Saias, | `ATK.FinalRoot.rota_contracao_morta`<br>`ATK.ContracaoDN.PisoLog` | `atk-kernel/ATK/FinalRoot.lean:133` @`282228a`<br>`atk-kernel/ATK/ContracaoDN.lean:114` @`282228a` | **REFUTED** |  |
| 7.3 | teorema | A cota uniforme \D{ATK.Conditional.Riemann.UniformLogBound} e uma margem $\exists\varepsilon>0,\ \forall N,\ D_N\ge\varepsilon$ são incompatíveis. | `ATK.Coexistence.O1_exclui_margem`<br>`ATK.Conditional.Riemann.UniformLogBound`<br>`ATK.UnifiedObligations.O1_iff_limitada`<br>`ATK.UnifiedObligations.nao_rh_refuta_O1` | `atk-kernel/ATK/Coexistence.lean:247` @`282228a`<br>`atk-kernel/ATK/Conditional/Riemann.lean:53` @`282228a`<br>`atk-kernel/ATK/UnifiedObligations.lean:82` @`282228a`<br>`atk-kernel/ATK/UnifiedObligations.lean:95` @`282228a` | **VERIFIED** |  |
| 7.4 | teorema | Quebra de critérios: Cada equivalência $\RH\iff X$ do kernel dá $\mathrm{ZeroForaDaLinha}\to\neg X$. Instâncias: $D_N\to0$, os polinômios de Jensen de $\Xi$ com raízes reais, o critério $\eta$, a energia do hexagrama, os | `ATK.QuebraNaoRH.quebra`<br>`ATK.QuebraNaoRH.quebra_DN`<br>`ATK.QuebraNaoRH.quebra_jensen`<br>`ATK.QuebraNaoRH.quebra_eta`<br>`ATK.QuebraNaoRH.quebra_energia`<br>`ATK.QuebraNaoRH.quebra_colares`<br>`ATK.QuebraNaoRH.quebra_kdy`<br>`ATK.QuebraNaoRH.quebra_dispersao` | `atk-kernel/ATK/QuebraNaoRH.lean:28` @`282228a`<br>`atk-kernel/ATK/QuebraNaoRH.lean:32` @`282228a`<br>`atk-kernel/ATK/QuebraNaoRH.lean:35` @`282228a`<br>`atk-kernel/ATK/QuebraNaoRH.lean:39` @`282228a`<br>`atk-kernel/ATK/QuebraNaoRH.lean:42` @`282228a`<br>`atk-kernel/ATK/QuebraNaoRH.lean:46` @`282228a`<br>`atk-kernel/ATK/QuebraNaoRH.lean:50` @`282228a`<br>`atk-kernel/ATK/QuebraNaoRH.lean:54` @`282228a` | **VERIFIED** |  |
| 7.5 | teorema | A inversão $z\mapsto1/z$ é um homeomorfismo involutivo da esfera $\mathbb C\cup\{\infty\}$ que troca $0$ e $\infty$. Com $w(s)=s/(1-s)$, a simetria $s\mapsto1-s$ da equação funcional vira $w\mapsto1/w$, e $\|w(s)\|=1\iff | `ATK.EsferaInversao.homeoInv`<br>`ATK.EsferaInversao.troca_zero_infinito`<br>`ATK.EsferaInversao.w_one_sub`<br>`ATK.EsferaInversao.norm_w_eq_one_iff`<br>`ATK.EsferaInversao.rh_iff_circulo`<br>`ATK.EsferaInversao.naoRH_iff_disco` | `atk-kernel/ATK/EsferaInversao.lean:86` @`282228a`<br>`atk-kernel/ATK/EsferaInversao.lean:94` @`282228a`<br>`atk-kernel/ATK/EsferaInversao.lean:103` @`282228a`<br>`atk-kernel/ATK/EsferaInversao.lean:109` @`282228a`<br>`atk-kernel/ATK/EsferaInversao.lean:126` @`282228a`<br>`atk-kernel/ATK/EsferaInversao.lean:140` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 7.6 | teorema | Ordens e resíduo de $\zeta'/\zeta$: Guardando cada quantidade como germe com ordem $m\in\mathbb Z$ e coeficiente líder não nulo, $0\cdot\infty$ e $0/0$ com ordem total nula tendem à razão dos coeficientes líderes; $\zeta | `ATK.ZeroInfinito.lhopital_ordem`<br>`ATK.ZeroInfinito.lhopital_quociente`<br>`ATK.ZeroInfinito.germe_zeta_um`<br>`ATK.ZeroInfinito.ordem_zeta_finita`<br>`ATK.ZeroInfinito.ordem_pos_de_zero`<br>`ATK.ZeroInfinito.residuo_log_deriv` | `atk-kernel/ATK/ZeroInfinito.lean:61` @`282228a`<br>`atk-kernel/ATK/ZeroInfinito.lean:85` @`282228a`<br>`atk-kernel/ATK/ZeroInfinito.lean:111` @`282228a`<br>`atk-kernel/ATK/ZeroInfinito.lean:132` @`282228a`<br>`atk-kernel/ATK/ZeroInfinito.lean:186` @`282228a`<br>`atk-kernel/ATK/ZeroInfinito.lean:177` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 7.7 | teorema | O alvo correto: $\RH$ se e só se existe $E$ com $D_N\le E_N/N$ e $E_N=o(N)$. Para $d>0$, $d_N\to0$ se e só se a soma dos ganhos logarítmicos $\sum-\log(d_{k+1}/d_k)$ diverge. | `ATK.SetaDN.rh_iff_energia_o`<br>`ATK.SetaDN.tendsto_zero_iff_soma_log` | `atk-kernel/ATK/SetaDN.lean:118` @`282228a`<br>`atk-kernel/ATK/SetaDN.lean:138` @`282228a` | **VERIFIED** |  |
| 7.8 | teorema | Etapas aritméticas: $\sum_{k\le m}\mu(k)\lfloor m/k\rfloor=1$. O resíduo $B_N(m)$ do coeficiente $\mu$ truncado e corrigido em $N$ é nulo para $m<N$, tem forma fracionária, é periódico com período $\operatorname{mmc}(1,\ | `ATK.SetaDN.moebius_floor`<br>`ATK.ResiduoMoebius.B_frac`<br>`ATK.ResiduoMoebius.B_nulo_abaixo`<br>`ATK.ResiduoMoebius.B_periodico_mmc`<br>`ATK.ResiduoMoebius.media_periodica`<br>`ATK.ResiduoMoebius.cauda_abel`<br>`ATK.ResiduoMoebius.peso_bloco` | `atk-kernel/ATK/SetaDN.lean:169` @`282228a`<br>`atk-kernel/ATK/ResiduoMoebius.lean:68` @`282228a`<br>`atk-kernel/ATK/ResiduoMoebius.lean:47` @`282228a`<br>`atk-kernel/ATK/ResiduoMoebius.lean:100` @`282228a`<br>`atk-kernel/ATK/ResiduoMoebius.lean:126` @`282228a`<br>`atk-kernel/ATK/ResiduoMoebius.lean:212` @`282228a`<br>`atk-kernel/ATK/ResiduoMoebius.lean:220` @`282228a` | **VERIFIED** |  |
| 7.9 | teorema | Em $N\le m<2N$, $B_N(m)=M(m)-C_N$, com $M$ a função de Mertens, e $\sum_{N\le m<2N}(M(m)-C_N)^2\le4N^2W_N$. | `ATK.RotaNaoSuavizada.B_bloco`<br>`ATK.RotaNaoSuavizada.bloco_cota`<br>`ATK.RotaNaoSuavizada.mertens_bloco` | `atk-kernel/ATK/RotaNaoSuavizada.lean:26` @`282228a`<br>`atk-kernel/ATK/RotaNaoSuavizada.lean:46` @`282228a`<br>`atk-kernel/ATK/RotaNaoSuavizada.lean:62` @`282228a` | **VERIFIED** |  |
| 7.10 | teorema | Integral $\to$ série: Para os coeficientes $c_B$ do $\mu$ truncado e corrigido em $N$, o resíduo $r(t)$ é nulo para $t>1$, vale $B_N(m)$ em $(1/(m+1),1/m]$, e $r^2$ é integrável. Logo \[ \\|r\\|^2=\sum_{m\ge1}B_N(m)^2\Bi | `ATK.ResiduoPontual.soma_cB_div`<br>`ATK.ResiduoPontual.residuo_maior_que_um`<br>`ATK.ResiduoPontual.residuo_no_intervalo`<br>`ATK.ResiduoPontual.integrableOn_r_sq`<br>`ATK.ResiduoPontual.residualSq_serie`<br>`ATK.ResiduoPontual.DN_le_serie` | `atk-kernel/ATK/ResiduoPontual.lean:51` @`282228a`<br>`atk-kernel/ATK/ResiduoPontual.lean:59` @`282228a`<br>`atk-kernel/ATK/ResiduoPontual.lean:75` @`282228a`<br>`atk-kernel/ATK/ResiduoPontual.lean:220` @`282228a`<br>`atk-kernel/ATK/ResiduoPontual.lean:234` @`282228a`<br>`atk-kernel/ATK/ResiduoPontual.lean:259` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 10.1 | refutacao | RH.2 sem gênero: ``Zeros reais negativos $\Rightarrow$ TN'' é falso sem hipótese de crescimento: $e^{w^2}$ não tem zeros (\D{ATK.ElosFortalecidos.expQuad_sem_zeros}), tem coeficientes $\ge0$ (\D{ATK.ElosFortalecidos.cExp | `ATK.ElosFortalecidos.rh2_sem_genero_refutado`<br>`ATK.ElosFortalecidos.expQuad_sem_zeros`<br>`ATK.ElosFortalecidos.cExpQuad_nonneg`<br>`ATK.ElosFortalecidos.expQuad_nao_tn`<br>`ATK.XiCresc.crescimento_B` | `atk-kernel/ATK/ElosFortalecidos.lean:64` @`282228a`<br>`atk-kernel/ATK/ElosFortalecidos.lean:50` @`282228a`<br>`atk-kernel/ATK/ElosFortalecidos.lean:32` @`282228a`<br>`atk-kernel/ATK/ElosFortalecidos.lean:52` @`282228a`<br>`atk-kernel/ATK/XiCrescimento.lean:295` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 10.2 | refutacao | RH.4 finito: $D_N>0$ para todo $N$; não existe $N$ com $D_N=0$. \emph{Lição:} a rota por $D_N$ é essencialmente assintótica. | `ATK.ElosFortalecidos.rh4_finito_refutado` | `atk-kernel/ATK/ElosFortalecidos.lean:73` @`282228a` | **REFUTED** |  |
| 10.3 | refutacao | RH.1 estrito: Nenhuma matriz de Toeplitz triangular tem todas as entradas $>0$. \emph{Lição:} a única variante informativa de RH.1 é a não estrita. | `ATK.ElosFortalecidos.toep_nao_estrita` | `atk-kernel/ATK/ElosFortalecidos.lean:80` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 10.4 | refutacao | RH.3 não é suficiente: A sequência $1,6,6,3$ tem todas as janelas $3\times3$ com determinante $\ge0$ (\D{ATK.RHCD3Insuficiente.janela_det_nonneg}) e é log-côncava (\D{ATK.RHCD3Insuficiente.logconcava}), mas $1+6x+6x^2+3x | `ATK.RHCD3Insuficiente.cd3_nao_suficiente`<br>`ATK.RHCD3Insuficiente.janela_det_nonneg`<br>`ATK.RHCD3Insuficiente.logconcava`<br>`ATK.RHCD3Insuficiente.sem_raizes_reais`<br>`ATK.RHCD3Insuficiente.menor4_negativo`<br>`ATK.XiTP.strict_logconcavity_not_sufficient_three` | `atk-kernel/ATK/RHCD3Insuficiente.lean:71` @`282228a`<br>`atk-kernel/ATK/RHCD3Insuficiente.lean:35` @`282228a`<br>`atk-kernel/ATK/RHCD3Insuficiente.lean:40` @`282228a`<br>`atk-kernel/ATK/RHCD3Insuficiente.lean:52` @`282228a`<br>`atk-kernel/ATK/RHCD3Insuficiente.lean:44` @`282228a`<br>`atk-kernel/ATK/XiTP.lean:371` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 10.5 | refutacao | Positividade de $\operatorname{Re}\zeta'/\zeta$: A hipótese \D{ATK.Conditional.RiemannLogDerivative.LogDerivPositivity}, usada por uma rota condicional para RH, é falsa: $\operatorname{Re}(\zeta'/\zeta)(2)=-\sum\Lambda(n | `ATK.VarreduraHipoteses.re_logDeriv_dois_neg`<br>`ATK.VarreduraHipoteses.nao_logDerivPositivity`<br>`ATK.Conditional.RiemannLogDerivative.LogDerivPositivity` | `atk-kernel/ATK/VarreduraHipoteses.lean:30` @`282228a`<br>`atk-kernel/ATK/VarreduraHipoteses.lean:60` @`282228a`<br>`atk-kernel/ATK/Conditional/RiemannLogDerivative.lean:150` @`282228a` | **REFUTED** |  |
| 10.6 | refutacao | Decaimento por potência: $D_N\le CN^{-\delta}$ implicaria RH; sob $\neg\RH$ é falso sem hipótese, e sob o piso logarítmico de Burnol (hipótese explícita \D{ATK.ContracaoDN.PisoLog}) é falso também sob RH, assim como a va | `ATK.SetaDN.DecaiPotencia`<br>`ATK.SetaDN.potencia_implica_rh`<br>`ATK.SetaDN.potencia_refutada_fora`<br>`ATK.SetaDN.potencia_refutada_de_piso`<br>`ATK.SetaDN.energia_potencia_refutada`<br>`ATK.SetaDN.uniforme_refutada`<br>`ATK.ContracaoDN.PisoLog` | `atk-kernel/ATK/SetaDN.lean:41` @`282228a`<br>`atk-kernel/ATK/SetaDN.lean:52` @`282228a`<br>`atk-kernel/ATK/SetaDN.lean:102` @`282228a`<br>`atk-kernel/ATK/SetaDN.lean:95` @`282228a`<br>`atk-kernel/ATK/SetaDN.lean:106` @`282228a`<br>`atk-kernel/ATK/SetaDN.lean:240` @`282228a`<br>`atk-kernel/ATK/ContracaoDN.lean:114` @`282228a` | **REFUTED** |  |
| 10.7 | refutacao | Contração geométrica de $D_N$: Impossível sob o piso logarítmico (\D{ATK.FinalRoot.rota_contracao_morta}); a sub-rota polinomial ($D_N\le(b/(N+b))^c$) também é incompatível com o piso, mas essa incompatibilidade está reg | `ATK.FinalRoot.rota_contracao_morta` | `atk-kernel/ATK/FinalRoot.lean:133` @`282228a` | **REFUTED** |  |
| 10.8 | lacuna | Um termo de \D{RiemannHypothesis} ou de $\neg$\D{RiemannHypothesis}. Pelas equivalências do Capítulo~\ref{cap:rh-enunciado}, basta qualquer uma das formas: todos os menores de $T(a_n)$ $\ge0$; $D_\infty=0$; \D{ATK.ForaDa | `RiemannHypothesis`<br>`ATK.ForaDaLinha.ZeroFora` | Mathlib/Lean core<br>`atk-kernel/ATK/ForaDaLinha.lean:34` @`282228a` | **PROOF_REQUIRED** | o tipo-alvo já está no kernel (RiemannHypothesis, ATK.ForaDaLinha.ZeroFora); falta um termo que o habite |
| 12.1 | teorema | $P\subseteq NP$; $P$ é fechada por reduções de Karp computadas por \texttt{FinTM2} em tempo polinomial; as reduções compõem. | `ATK.ModeloPNP.P_sub_NP`<br>`ATK.ModeloPNP.P_fechada_red`<br>`ATK.ModeloPNP.red_trans` | `atk-kernel/ATK/ModeloPNP.lean:236` @`282228a`<br>`atk-kernel/ATK/ModeloPNP.lean:252` @`282228a`<br>`atk-kernel/ATK/ModeloPNP.lean:262` @`282228a` | **VERIFIED** |  |
| 12.2 | teorema | Cook--Levin no modelo genuíno: SAT $\in NP$, e toda linguagem de $NP$ se reduz a SAT por uma redução de Karp computada por uma \texttt{FinTM2} em tempo polinomial. A ponte B4 está provada no kernel. | `ATK.SATemNP.sat_em_NP_modelo`<br>`ATK.CookLevinNP.red_SAT`<br>`ATK.CookLevinNP.cookLevin` | `atk-kernel/ATK/SATemNP.lean:1304` @`282228a`<br>`atk-kernel/ATK/CookLevinNP.lean:693` @`282228a`<br>`atk-kernel/ATK/CookLevinNP.lean:701` @`282228a` | **VERIFIED** |  |
| 12.3 | teorema | Savage, $P\subseteq P/\mathrm{poly}$: Toda linguagem de \D{ATK.LigacaoPNP.classeP} tem circuitos de tamanho polinomial, pelo tableau determinístico em camadas. | `ATK.PemPpoly.pemPpoly`<br>`ATK.LigacaoPNP.classeP` | `atk-kernel/ATK/PemPpoly.lean:752` @`282228a`<br>`atk-kernel/ATK/LigacaoPNP.lean:59` @`282228a` | **VERIFIED** |  |
| 12.4 | teorema | Fidelidade: O enunciado paramétrico $P\ne NP$ sobre a instância \D{ATK.ModeloPNP.modeloPNP} é o enunciado fiel. Com Cook--Levin, $P\ne NP\iff$ SAT $\notin P$ (\D{ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P}). | `ATK.EnunciadosOficiais.pnp_iff_modelo`<br>`ATK.ModeloPNP.modeloPNP`<br>`ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P` | `atk-kernel/ATK/EnunciadosOficiais.lean:62` @`282228a`<br>`atk-kernel/ATK/ModeloPNP.lean:306` @`282228a`<br>`atk-kernel/ATK/Conditional/PvsNP.lean:62` @`282228a` | **VERIFIED** |  |
| 13.1 | teorema | Shannon: Para $n\ge4$ existe uma função de $n$ bits sem circuito com $\le2^n/(8n)$ portas; existe uma família fora de $P/\mathrm{poly}$. | `ATK.Shannon.shannon`<br>`ATK.Shannon.familia_fora_de_Ppoly` | `atk-kernel/ATK/Shannon.lean:114` @`282228a`<br>`atk-kernel/ATK/Shannon.lean:147` @`282228a` | **VERIFIED** |  |
| 13.2 | teorema | Cota linear explícita: Se $f$ depende das $n$ entradas, todo circuito de $f$ com $s$ portas tem $n\le2s+1$; em particular para o ``ou'' de $n$ bits. | `ATK.CircuitoExplicito.cota_linear`<br>`ATK.CircuitoExplicito.ou_cota` | `atk-kernel/ATK/CircuitoExplicito.lean:101` @`282228a`<br>`atk-kernel/ATK/CircuitoExplicito.lean:140` @`282228a` | **VERIFIED** |  |
| 14.1 | metateorema | Baker--Gill--Solovay, 1975: Existem oráculos $A$ e $B$ com $P^A=NP^A$ e $P^B\ne NP^B$. Logo nenhuma prova que relativiza (que continue válida na presença de qualquer oráculo) decide P vs NP. | — | — | **PROOF_REQUIRED** | theorem baker_gill_solovay : ∃ A B : Oracle, P^A = NP^A ∧ P^B ≠ NP^B  -- falta na Mathlib e no M-Core o modelo de máquina com oráculo (Turing.FinTM2 não tem oráculo) e as classes relativizadas |
| 14.2 | metateorema | Razborov--Rudich, 1997: Se existem funções pseudoaleatórias suficientemente fortes, nenhuma ``prova natural'' (propriedade combinatória construtiva e ampla) dá cotas superpolinomiais de circuito para funções de $NP$. | — | — | **PROOF_REQUIRED** | theorem razborov_rudich (hPRF : ExistsStrongPRF) : ¬ ∃ Φ : NaturalProperty, Φ.Useful SuperPolyCircuits NP  -- faltam circuitos booleanos com tamanho, funções pseudoaleatórias e a noção de prova natural |
| 14.3 | metateorema | Aaronson--Wigderson, 2009: Técnicas que ``algebrizam'' (como as de aritmetização de IP $=$ PSPACE) também não decidem P vs NP. | — | — | **PROOF_REQUIRED** | theorem aaronson_wigderson : ∃ A Ã, AlgExtension A Ã ∧ NP^A ⊆ P^Ã ∧ ∃ B B̃, AlgExtension B B̃ ∧ ¬ NP^B ⊆ P^B̃  -- faltam oráculos, extensões algébricas e classes relativizadas |
| 16.1 | refutacao | O enunciado paramétrico não decide: $P\ne NP$ paramétrico é verdadeiro num modelo de complexidade e falso noutro. \emph{Lição:} só o enunciado sobre \texttt{FinTM2} tem conteúdo; foi por isso que o projeto escreveu \D{AT | `ATK.FinalRoot.pnp_depende_do_modelo`<br>`ATK.LigacaoPNP.PneNP` | `atk-kernel/ATK/FinalRoot.lean:151` @`282228a`<br>`atk-kernel/ATK/LigacaoPNP.lean:65` @`282228a` | **VERIFIED** |  |
| 16.2 | lacuna | Um termo de \D{ATK.LigacaoPNP.PneNP} ou da sua negação. Pelo lado positivo, basta SAT $\notin$ \D{ATK.LigacaoPNP.classeP}, ou uma linguagem de \D{ATK.LigacaoPNP.classeNP} fora de $P/\mathrm{poly}$; pelo lado negativo, um | `ATK.LigacaoPNP.PneNP`<br>`ATK.LigacaoPNP.classeP`<br>`ATK.LigacaoPNP.classeNP` | `atk-kernel/ATK/LigacaoPNP.lean:65` @`282228a`<br>`atk-kernel/ATK/LigacaoPNP.lean:59` @`282228a`<br>`atk-kernel/ATK/LigacaoPNP.lean:62` @`282228a` | **PROOF_REQUIRED** | o tipo-alvo já está no kernel (ATK.LigacaoPNP.PneNP, ATK.LigacaoPNP.classeP, ATK.LigacaoPNP.classeNP); falta um termo que o habite |
| 18.1 | teorema | Fidelidade: O enunciado paramétrico (A) sobre o modelo genuíno \D{ATK.LigacaoNS.modeloNS} é exatamente o enunciado acima. | `ATK.LigacaoNS.clayA_iff`<br>`ATK.EnunciadosOficiais.ns_iff_clay`<br>`ATK.LigacaoNS.modeloNS` | `atk-kernel/ATK/LigacaoNS.lean:117` @`282228a`<br>`atk-kernel/ATK/EnunciadosOficiais.lean:58` @`282228a`<br>`atk-kernel/ATK/LigacaoNS.lean:108` @`282228a` | **VERIFIED** |  |
| 18.2 | teorema | Critério de explosão da enstrofia: No modelo genuíno: se a solução não é global, a enstrofia $\int\|\nabla u\|^2$ não fica limitada no intervalo maximal. (Leray; Beale--Kato--Majda.) | `ATK.NSCriterio.criterio`<br>`ATK.NSCriterio.solucaoGlobal_compat`<br>`ATK.NSCriterio.solucaoLocal_compat`<br>`ATK.NSCriterio.enstrofia_eq_Q` | `atk-kernel/ATK/NSCriterio.lean:228` @`282228a`<br>`atk-kernel/ATK/NSCriterio.lean:198` @`282228a`<br>`atk-kernel/ATK/NSCriterio.lean:92` @`282228a`<br>`atk-kernel/ATK/NSCriterio.lean:220` @`282228a` | **VERIFIED** |  |
| 18.3 | teorema | B3 e a cota a priori da enstrofia no modelo genuíno (obrigação O3, \D{ATK.Conditional.NavierStokes.EnstrophyAPrioriBound}) implicam o enunciado (A). | `ATK.LigacaoNS.clay_ns_condicional`<br>`ATK.Conditional.NavierStokes.EnstrophyAPrioriBound` | `atk-kernel/ATK/LigacaoNS.lean:229` @`282228a`<br>`atk-kernel/ATK/Conditional/NavierStokes.lean:51` @`282228a` | **VERIFIED** |  |
| 19.1 | teorema | condicional a NS.1: Com NS.1, um dado com $bM^2<a$ e enstrofia inicial $<M$ tem enstrofia limitada por $M$ para todo $t\ge0$. | `ATK.ObligationChains.ns_dado_pequeno` | `atk-kernel/ATK/ObligationChains.lean:141` @`282228a` | **VERIFIED** |  |
| 19.2 | teorema | Taxa de Leray: Se $y>0$, $y'\le by^3$ em $[t_0,T)$ e $y\to+\infty$ em $T^-$, então $1\le2b(T-t)y(t)^2$. | `ATK.NSExplosao.taxa_leray` | `atk-kernel/ATK/NSExplosao.lean:33` @`282228a` | **VERIFIED** |  |
| 20.1 | obrigacao | Classificar (A) no kernel como $\Pi^1_2$, dando a codificação real das soluções. \estado{OPEN_MATH} | `ATK.LigacaoNS.clayA_iff` | `atk-kernel/ATK/LigacaoNS.lean:117` @`282228a` | **OPEN_MATH** | ∃ φ : Formula₂ (second-order arithmetic), φ.IsPi12 ∧ (ClayNS.A ↔ ⟦φ⟧)  -- falta a codificação real das soluções de Navier–Stokes em aritmética de segunda ordem |
| 22.1 | refutacao | NS.1 não controla dados grandes: Para $a,b,y_0>0$ com $a<by_0^2$ existe $T>0$ e uma solução de $y'=-ay+by^3$ com $y(0)=y_0$ e $y\to+\infty$ em $T^-$. \emph{Lição:} a desigualdade NS.1, sozinha, é compatível com explosão  | `ATK.NSExplosao.explosao_comparacao` | `atk-kernel/ATK/NSExplosao.lean:81` @`282228a` | **VERIFIED** |  |
| 22.2 | refutacao | O enunciado paramétrico não decide: O enunciado (A) paramétrico é verdadeiro num modelo e falso noutro. | `ATK.FinalRoot.ns_depende_do_modelo` | `atk-kernel/ATK/FinalRoot.lean:139` @`282228a` | **VERIFIED** |  |
| 22.3 | lacuna | Um termo de \D{ATK.ClosedMathReal.NSReal} ou da sua negação. Pelo lado positivo, com B3 já provado, basta \D{ATK.Conditional.NavierStokes.EnstrophyAPrioriBound} no modelo genuíno; pelo lado negativo, um dado de Schwartz  | `ATK.ClosedMathReal.NSReal`<br>`ATK.Conditional.NavierStokes.EnstrophyAPrioriBound` | `atk-kernel/ATK/ClosedMathReal.lean:37` @`282228a`<br>`atk-kernel/ATK/Conditional/NavierStokes.lean:51` @`282228a` | **OPEN_MATH** | o tipo-alvo já está no kernel (ATK.ClosedMathReal.NSReal, ATK.Conditional.NavierStokes.EnstrophyAPrioriBound); falta um termo que o habite |
| 24.1 | teorema | Para qualquer interpretação de ``corresponde'', o enunciado implica o núcleo \D{ATK.YMOficial.YMNucleo} (uma teoria de Wightman não trivial com lacuna). Com a interpretação vazia, o enunciado \emph{é} o núcleo: o grupo d | `ATK.YMOficial.clay_implica_nucleo`<br>`ATK.YMOficial.nucleo_sem_g`<br>`ATK.YMOficial.YMNucleo` | `atk-kernel/ATK/YMOficial.lean:158` @`282228a`<br>`atk-kernel/ATK/YMOficial.lean:167` @`282228a`<br>`atk-kernel/ATK/YMOficial.lean:144` @`282228a` | **VERIFIED** |  |
| 28.1 | refutacao | A família nula: A família de Schwinger nula satisfaz OS1--OS3 e tem lacuna para todo $\Delta$, mas é gaussiana. \emph{Lição:} sem a condição de não gaussianidade o enunciado seria trivial; ela é essencial. | `ATK.YMOS.nula_OS1`<br>`ATK.YMOS.nula_OS2`<br>`ATK.YMOS.nula_OS3`<br>`ATK.YMOS.nula_gap`<br>`ATK.YMOS.nula_gaussiana` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:204` @`282228a`<br>`atk-kernel/ATK/YMOsterwalderSchrader.lean:207` @`282228a`<br>`atk-kernel/ATK/YMOsterwalderSchrader.lean:205` @`282228a`<br>`atk-kernel/ATK/YMOsterwalderSchrader.lean:211` @`282228a`<br>`atk-kernel/ATK/YMOsterwalderSchrader.lean:225` @`282228a` | **VERIFICATION_REQUIRED** |  |
| 28.2 | refutacao | A teoria trivial na forma de Wightman: A teoria trivial tem lacuna e é gaussiana, e não é ``não trivial''. Mesma lição na forma de Wightman. | `ATK.YMOficial.trivial_gap`<br>`ATK.YMOficial.trivial_gaussiana`<br>`ATK.YMOficial.trivial_nao_e_nao_trivial` | `atk-kernel/ATK/YMOficial.lean:177` @`282228a`<br>`atk-kernel/ATK/YMOficial.lean:186` @`282228a`<br>`atk-kernel/ATK/YMOficial.lean:203` @`282228a` | **VERIFIED** |  |
| 28.3 | lacuna | Um termo de \D{ATK.YMOS.YM_OS} ou da sua negação; para o enunciado original, mais a ponte OS $\to$ Wightman. Pelo lado positivo, para cada $G$, o limite contínuo da rede de Wilson com OS1--OS3, não gaussiano e com lacuna | `ATK.YMOS.YM_OS` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:184` @`282228a` | **PROOF_REQUIRED** | o tipo-alvo já está no kernel (ATK.YMOS.YM_OS); falta um termo que o habite |
| 30.1 | teorema | A continuação é única, a ordem em $s=1$ não depende da escolha, e (dado o enunciado) $L(E,1)=0$ se e só se o posto é positivo. | `ATK.LigacaoBSD.continuacao_unica`<br>`ATK.LigacaoBSD.ordem_bem_definida`<br>`ATK.LigacaoBSD.zero_iff_posto_pos` | `atk-kernel/ATK/LigacaoBSD.lean:54` @`282228a`<br>`atk-kernel/ATK/LigacaoBSD.lean:65` @`282228a`<br>`atk-kernel/ATK/LigacaoBSD.lean:71` @`282228a` | **VERIFIED** |  |
| 30.2 | teorema | Fidelidade, condicional: Sob modularidade (\D{ATK.LigacaoBSD.Modularidade}) e Mordell--Weil (\D{ATK.LigacaoBSD.MordellWeil}), teoremas publicados que ainda não estão na Mathlib e entram como hipóteses, o portão paramétri | `ATK.BSDRefinada.bsdFull_iff`<br>`ATK.LigacaoBSD.posto_iff`<br>`ATK.LigacaoBSD.Modularidade`<br>`ATK.LigacaoBSD.MordellWeil`<br>`ATK.BSDRefinada.bsdFull_iff_fraco` | `atk-kernel/ATK/BSDRefinada.lean:293` @`282228a`<br>`atk-kernel/ATK/LigacaoBSD.lean:111` @`282228a`<br>`atk-kernel/ATK/LigacaoBSD.lean:85` @`282228a`<br>`atk-kernel/ATK/LigacaoBSD.lean:89` @`282228a`<br>`atk-kernel/ATK/BSDRefinada.lean:306` @`282228a` | **VERIFIED** |  |
| 34.1 | lacuna | Um termo de \D{ATK.BSDRefinada.ClayBSDCompleto} ou da sua negação. Pelo lado positivo, além da matemática aberta (posto analítico $\ge2$, fórmula refinada), a formalização de modularidade e de Mordell--Weil; pelo lado ne | `ATK.BSDRefinada.ClayBSDCompleto` | `atk-kernel/ATK/BSDRefinada.lean:288` @`282228a` | **PROOF_REQUIRED** | o tipo-alvo já está no kernel (ATK.BSDRefinada.ClayBSDCompleto); falta um termo que o habite |
| 36.1 | teorema | Com classe de ciclo nula, \D{ATK.HodgeOficial.HodgeOficial} vira ``toda classe de Hodge é zero''. A construção nula é coerente (aditiva, e $0$ é classe de Hodge), de modo que coerência não basta para fixar as construções | `ATK.HodgeOficial.hodge_cl_zero_iff`<br>`ATK.HodgeOficial.zero_coerente`<br>`ATK.HodgeOficial.HodgeOficial` | `atk-kernel/ATK/HodgeOficial.lean:123` @`282228a`<br>`atk-kernel/ATK/HodgeOficial.lean:162` @`282228a`<br>`atk-kernel/ATK/HodgeOficial.lean:98` @`282228a` | **VERIFIED** |  |
| 36.2 | teorema | Para construções coerentes (\D{ATK.HodgeOficial.Coerente}), a conjectura diz exatamente que as classes de Hodge são a imagem da classe de ciclo. | `ATK.HodgeOficial.hodge_iff_imagem`<br>`ATK.HodgeOficial.Coerente` | `atk-kernel/ATK/HodgeOficial.lean:143` @`282228a`<br>`atk-kernel/ATK/HodgeOficial.lean:137` @`282228a` | **VERIFIED** |  |
| 40.1 | refutacao | Construções degeneradas mudam o enunciado: Com classe de ciclo nula o enunciado passa a afirmar que toda classe de Hodge é zero. Com a cohomologia e a decomposição genuínas isso é falso (a classe de um hiperplano em $\ma | `ATK.HodgeOficial.hodge_cl_zero_iff` | `atk-kernel/ATK/HodgeOficial.lean:123` @`282228a` | **VERIFIED** |  |
| 40.2 | lacuna | Primeiro, construções \D{ATK.HodgeOficial.ConstrucoesHodge} genuínas (analitificação, de Rham, decomposição de Hodge, classe de ciclo), com a comparação com a cohomologia singular. Depois, um termo de \D{ATK.HodgeOficial | `ATK.HodgeOficial.ConstrucoesHodge`<br>`ATK.HodgeOficial.HodgeOficial` | `atk-kernel/ATK/HodgeOficial.lean:88` @`282228a`<br>`atk-kernel/ATK/HodgeOficial.lean:98` @`282228a` | **WITNESS_REQUIRED** | o tipo-alvo já está no kernel (ATK.HodgeOficial.ConstrucoesHodge, ATK.HodgeOficial.HodgeOficial); falta um termo que o habite |
| 42.1 | teorema | sem pontes: Beal $\iff$ o residual de descida \D{ATK.BealFermatDescent.ExclusaoResidualDescida}: nenhuma solução com $a,b$ coprimos, fora das famílias em que $3$ ou $4$ divide o mdc dos expoentes e das famílias $(4,4,2)$ | `ATK.BealCompleto.beal_incondicional`<br>`ATK.BealFermatDescent.ExclusaoResidualDescida`<br>`ATK.BealFermatDescent.beal_iff_residual_descida`<br>`ATK.BealFermatDescent.descida_iff_pairwise` | `atk-kernel/ATK/BealCompleto.lean:56` @`282228a`<br>`atk-kernel/ATK/BealFermatDescent.lean:57` @`282228a`<br>`atk-kernel/ATK/BealFermatDescent.lean:75` @`282228a`<br>`atk-kernel/ATK/BealFermatDescent.lean:85` @`282228a` | **VERIFIED** |  |
| 42.2 | teorema | condicional: Sob as pontes B2 (Fermat--Wiles, \D{FermatLastTheorem}) e B8 (Darmon--Merel, \D{ATK.BealDarmonMerel.DarmonMerel}), Beal $\iff$ \D{ATK.BealCompleto.ExclusaoResidualFinal}. | `ATK.BealCompleto.beal_teorema_completo`<br>`FermatLastTheorem`<br>`ATK.BealDarmonMerel.DarmonMerel`<br>`ATK.BealCompleto.ExclusaoResidualFinal` | `atk-kernel/ATK/BealCompleto.lean:61` @`282228a`<br>Mathlib/Lean core<br>`atk-kernel/ATK/BealDarmonMerel.lean:51` @`282228a`<br>`atk-kernel/ATK/BealCompleto.lean:40` @`282228a` | **VERIFIED** |  |
| 42.3 | teorema | Sem atalho: Beal implica o residual final, sem pontes. | `ATK.BealCompleto.residual_de_beal` | `atk-kernel/ATK/BealCompleto.lean:71` @`282228a` | **VERIFIED** |  |
| 42.4 | teorema | Beal $\iff\forall B$, \D{ATK.UnifiedObligations.bealCaixa}~$B$. | `ATK.UnifiedObligations.beal_iff_caixas`<br>`ATK.UnifiedObligations.bealCaixa` | `atk-kernel/ATK/UnifiedObligations.lean:113` @`282228a`<br>`atk-kernel/ATK/UnifiedObligations.lean:103` @`282228a` | **VERIFIED** |  |
| 43.1 | teorema | Se FLT vale para o expoente $n$ e $n$ divide $x$, $y$ e $z$, então $a^x+b^y=c^z$ não tem solução com $a,b,c>0$. Com \D{fermatLastTheoremThree} e \D{fermatLastTheoremFour} da Mathlib: Beal vale, para todas as bases, sempr | `ATK.BealUniforme.sem_solucao_de_flt`<br>`ATK.BealUniforme.beal_familia`<br>`fermatLastTheoremThree`<br>`fermatLastTheoremFour` | `atk-kernel/ATK/BealUniforme.lean:24` @`282228a`<br>`atk-kernel/ATK/BealUniforme.lean:50` @`282228a`<br>Mathlib/Lean core<br>Mathlib/Lean core | **VERIFICATION_REQUIRED** |  |
| 46.1 | refutacao | Caixas finitas não dão a lei uniforme: Nenhuma quantidade finita de caixas verificadas implica Beal: o elo Beal.1 (\D{ATK.ObligationChains.Beal_Caixas}) é a afirmação para \emph{todas} as caixas. As caixas são testemunha | `ATK.ObligationChains.Beal_Caixas`<br>`ATK.ObligationChains.Beal_Caixas` | `atk-kernel/ATK/ObligationChains.lean:104` @`282228a`<br>`atk-kernel/ATK/ObligationChains.lean:104` @`282228a` | **PROOF_REQUIRED** | metaenunciado sobre provabilidade: ∀ n, ¬ (T ⊢ (∀ caixa ≤ n, sem contraexemplo de Beal) ⟹ BealConjecture) para uma teoria T consistente que não decide Beal; exige o predicado de prova de 4.4 (ausente). Em Lean puro a implicação não é refutável sem decidir Beal |
| 46.2 | lacuna | Um termo de \D{ATK.Conditional.Beal.BealConjecture} ou da sua negação. Pelo lado positivo, basta \D{ATK.BealFermatDescent.ExclusaoResidualDescida} (sem pontes) ou, com B2 e B8, \D{ATK.BealCompleto.ExclusaoResidualFinal}; | `ATK.Conditional.Beal.BealConjecture`<br>`ATK.BealFermatDescent.ExclusaoResidualDescida`<br>`ATK.BealCompleto.ExclusaoResidualFinal` | `atk-kernel/ATK/Conditional/Beal.lean:28` @`282228a`<br>`atk-kernel/ATK/BealFermatDescent.lean:57` @`282228a`<br>`atk-kernel/ATK/BealCompleto.lean:40` @`282228a` | **PROOF_REQUIRED** | o tipo-alvo já está no kernel (ATK.Conditional.Beal.BealConjecture, ATK.BealFermatDescent.ExclusaoResidualDescida, ATK.BealCompleto.ExclusaoResidualFinal); falta um termo que o habite |

### Passos da rota (tabelas geradas do FINAL_ROOT)

| Elo | Papel | Lean | Local | Estado | Falta |
|---|---|---|---|---|---|
| RH.c.rh_iff_tn | equivalência | `ATK.MapaLacunas.rh_iff_tn` | `atk-kernel/ATK/MapaLacunas.lean:45` @`282228a` | **VERIFIED** |  |
| RH.c.rh_de_tn | redução | `ATK.ObligationChains.rh_de_tn` | `atk-kernel/ATK/ObligationChains.lean:42` @`282228a` | **VERIFIED** |  |
| RH.c.tn_janela | redução | `ATK.ObligationChains.tn_janela` | `atk-kernel/ATK/ObligationChains.lean:71` @`282228a` | **VERIFIED** |  |
| RH.c.tn_cd3 | redução | `ATK.ObligationChains.tn_cd3` | `atk-kernel/ATK/ObligationChains.lean:75` @`282228a` | **VERIFIED** |  |
| RH.c.rh_de_dinf | redução | `ATK.ObligationChains.rh_de_dinf` | `atk-kernel/ATK/ObligationChains.lean:95` @`282228a` | **VERIFIED** |  |
| RH.c.dinf_iff_tn | equivalência | `ATK.MapaLacunas.dinf_iff_tn` | `atk-kernel/ATK/MapaLacunas.lean:73` @`282228a` | **VERIFIED** |  |
| RH.c.nao_rh_de_menor | critério de refutação | `ATK.MapaLacunas.nao_rh_de_menor` | `atk-kernel/ATK/MapaLacunas.lean:49` @`282228a` | **VERIFIED** |  |
| RH.c.nao_rh_de_janela | critério de refutação | `ATK.MapaLacunas.nao_rh_de_janela` | `atk-kernel/ATK/MapaLacunas.lean:55` @`282228a` | **VERIFIED** |  |
| RH.c.nao_rh_de_janelaK | critério de refutação | `ATK.MapaLacunas.nao_rh_de_janelaK` | `atk-kernel/ATK/MapaLacunas.lean:60` @`282228a` | **VERIFIED** |  |
| RH.c.rh_iff_genero0 | equivalência | `ATK.XiCresc.rh_iff_genero0` | `atk-kernel/ATK/XiCrescimento.lean:350` @`282228a` | **VERIFIED** |  |
| RH.c.rh_iff_menores | equivalência | `ATK.XiCresc.rh_iff_menores` | `atk-kernel/ATK/XiCrescimento.lean:341` @`282228a` | **VERIFIED** |  |
| RH.c.vazio | equivalência | `ATK.ForaDaLinha.riemann_iff_vazio` | `atk-kernel/ATK/ForaDaLinha.lean:37` @`282228a` | **VERIFIED** |  |
| RH.c.DN | equivalência | `ATK.NecessidadeRH.rh_iff_DN` | `atk-kernel/ATK/NecessidadeRH.lean:396` @`282228a` | **VERIFIED** |  |
| RH.c.iInf_DN | equivalência | `ATK.NecessidadeRH.rh_iff_iInf_DN` | `atk-kernel/ATK/NecessidadeRH.lean:400` @`282228a` | **VERIFIED** |  |
| RH.c.DN_tendsto | prova | `ATK.RiemannConcrete.DN_tendsto_iInf` | `atk-kernel/ATK/RiemannConcrete.lean:70` @`282228a` | **VERIFIED** |  |
| RH.c.unificada | equivalência | `ATK.UnifiedObligations.rh_unificada` | `atk-kernel/ATK/UnifiedObligations.lean:52` @`282228a` | **VERIFIED** |  |
| RH.c.O1_limitada | equivalência | `ATK.UnifiedObligations.O1_iff_limitada` | `atk-kernel/ATK/UnifiedObligations.lean:82` @`282228a` | **VERIFIED** |  |
| RH.c.baez_duarte | equivalência | `ATK.BaezDuarteBridge.baezDuarteCriterion` | `atk-kernel/ATK/BaezDuarteBridge.lean:370` @`282228a` | **VERIFIED** |  |
| RH.c.bd_descarregado | descarga | `ATK.VarreduraHipoteses.bd_descarregado` | `atk-kernel/ATK/VarreduraHipoteses.lean:26` @`282228a` | **VERIFIED** |  |
| RH.c.energia_o | equivalência | `ATK.SetaDN.rh_iff_energia_o` | `atk-kernel/ATK/SetaDN.lean:118` @`282228a` | **VERIFIED** |  |
| RH.c.potencia_implica_rh | redução | `ATK.SetaDN.potencia_implica_rh` | `atk-kernel/ATK/SetaDN.lean:52` @`282228a` | **VERIFIED** |  |
| RH.c.bloco_cota | prova | `ATK.RotaNaoSuavizada.bloco_cota` | `atk-kernel/ATK/RotaNaoSuavizada.lean:46` @`282228a` | **VERIFIED** |  |
| RH.c.cauda_abel | prova | `ATK.ResiduoMoebius.cauda_abel` | `atk-kernel/ATK/ResiduoMoebius.lean:212` @`282228a` | **VERIFIED** |  |
| RH.c.zero_vezes_infinito | prova | `ATK.CertificadosZeta.zero_vezes_infinito` | `atk-kernel/ATK/CertificadosZeta.lean:61` @`282228a` | **VERIFIED** |  |
| RH.c.quebra | prova | `ATK.QuebraNaoRH.quebra` | `atk-kernel/ATK/QuebraNaoRH.lean:28` @`282228a` | **VERIFIED** |  |
| RH.c.dinf_incond | equivalência | `ATK.Incondicionais.DInfinito.rh_iff_dInf_eq_zero` | `atk-kernel/ATK/Incondicionais.lean:37` @`282228a` | **VERIFIED** |  |
| RH.c.entradas_incond | equivalência | `ATK.Incondicionais.FechamentoO1.entradas_iff_rh` | `atk-kernel/ATK/Incondicionais.lean:38` @`282228a` | **VERIFIED** |  |
| RH.c.bd_incond | equivalência | `ATK.Incondicionais.RHConvergence.rh_iff_limit_zero_of_criterion` | `atk-kernel/ATK/Incondicionais.lean:39` @`282228a` | **VERIFIED** |  |
| w_RH.F1 | equivalência | `ATK.SubelosRH.rh_iff_Z` | `atk-kernel/ATK/SubelosRH.lean:63` @`282228a` | **VERIFIED** |  |
| w_RH.F2 | equivalência | `ATK.SubelosRH.rh_iff_largura` | `atk-kernel/ATK/SubelosRH.lean:104` @`282228a` | **VERIFIED** |  |
| w_RH.F3 | equivalência | `ATK.SubelosRH.rh_iff_RHAte` | `atk-kernel/ATK/SubelosRH.lean:81` @`282228a` | **VERIFIED** |  |
| w_RH.F4 | equivalência | `ATK.SubelosRH.rh_iff_E` | `atk-kernel/ATK/SubelosRH.lean:168` @`282228a` | **VERIFIED** |  |
| w_RH.F5 | redução | `ATK.SubelosRH.rh_de_suaveLog` | `atk-kernel/ATK/SubelosRH.lean:133` @`282228a` | **VERIFIED** |  |
| RH.r.rh2_sem_genero | refutação | `ATK.ElosFortalecidos.rh2_sem_genero_refutado` | `atk-kernel/ATK/ElosFortalecidos.lean:64` @`282228a` | **REFUTED** |  |
| RH.r.rh4_finito | refutação | `ATK.ElosFortalecidos.rh4_finito_refutado` | `atk-kernel/ATK/ElosFortalecidos.lean:73` @`282228a` | **REFUTED** |  |
| RH.r.cd3_insuficiente | refutação | `ATK.RHCD3Insuficiente.cd3_nao_suficiente` | `atk-kernel/ATK/RHCD3Insuficiente.lean:71` @`282228a` | **REFUTED** |  |
| RH.r.logconcavidade | refutação | `ATK.XiTP.strict_logconcavity_not_sufficient_three` | `atk-kernel/ATK/XiTP.lean:371` @`282228a` | **REFUTED** |  |
| RH.r.logDerivPositivity | refutação | `ATK.Conditional.RiemannLogDerivative.LogDerivPositivity` | `atk-kernel/ATK/Conditional/RiemannLogDerivative.lean:150` @`282228a` | **REFUTED** |  |
| RH.r.potencia | refutação | `ATK.SetaDN.DecaiPotencia` | `atk-kernel/ATK/SetaDN.lean:41` @`282228a` | **REFUTED** |  |
| RH.r.uniforme | refutação | `ATK.SetaDN.uniforme_refutada` | `atk-kernel/ATK/SetaDN.lean:240` @`282228a` | **REFUTED** |  |
| RH.r.contracao | refutação | `ATK.FinalRoot.rota_contracao_morta` | `atk-kernel/ATK/FinalRoot.lean:133` @`282228a` | **REFUTED** |  |
| w_RH.F8.2 | prova | `ATK.SetaDN.potencia_refutada_de_piso` | `atk-kernel/ATK/SetaDN.lean:95` @`282228a` | **REFUTED** |  |
| PNP.c.sat_not_in_P | equivalência | `ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P` | `atk-kernel/ATK/Conditional/PvsNP.lean:62` @`282228a` | **VERIFIED** |  |
| PNP.c.modelo | equivalência | `ATK.EnunciadosOficiais.pnp_iff_modelo` | `atk-kernel/ATK/EnunciadosOficiais.lean:62` @`282228a` | **VERIFIED** |  |
| PNP.c.cook_levin | prova | `ATK.CookLevinNP.cookLevin` | `atk-kernel/ATK/CookLevinNP.lean:701` @`282228a` | **VERIFIED** |  |
| PNP.c.sat_em_NP | prova | `ATK.SATemNP.sat_em_NP_modelo` | `atk-kernel/ATK/SATemNP.lean:1304` @`282228a` | **VERIFIED** |  |
| PNP.c.P_sub_NP | prova | `ATK.ModeloPNP.P_sub_NP` | `atk-kernel/ATK/ModeloPNP.lean:236` @`282228a` | **VERIFIED** |  |
| PNP.c.ppoly | redução | `ATK.PemPpoly.p_ne_np_de_naoPpoly` | `atk-kernel/ATK/PemPpoly.lean:771` @`282228a` | **VERIFIED** |  |
| PNP.c.shannon | prova | `ATK.Shannon.shannon` | `atk-kernel/ATK/Shannon.lean:114` @`282228a` | **VERIFIED** |  |
| PNP.c.depende_modelo | prova | `ATK.FinalRoot.pnp_depende_do_modelo` | `atk-kernel/ATK/FinalRoot.lean:151` @`282228a` | **VERIFIED** |  |
| w_PNP.F1 | equivalência | `ATK.SubelosOutros.pne_np_iff` | `atk-kernel/ATK/SubelosOutros.lean:61` @`282228a` | **VERIFIED** |  |
| NS.c.clay | equivalência | `ATK.EnunciadosOficiais.ns_iff_clay` | `atk-kernel/ATK/EnunciadosOficiais.lean:58` @`282228a` | **VERIFIED** |  |
| NS.c.clayA | equivalência | `ATK.LigacaoNS.clayA_iff` | `atk-kernel/ATK/LigacaoNS.lean:117` @`282228a` | **VERIFIED** |  |
| NS.c.criterio | prova | `ATK.NSCriterio.criterio` | `atk-kernel/ATK/NSCriterio.lean:228` @`282228a` | **VERIFIED** |  |
| NS.c.dado_pequeno | prova | `ATK.ObligationChains.ns_dado_pequeno` | `atk-kernel/ATK/ObligationChains.lean:141` @`282228a` | **VERIFIED** |  |
| NS.c.regime_abaixo | prova | `ATK.UnifiedObligations.ns_regime_abaixo` | `atk-kernel/ATK/UnifiedObligations.lean:149` @`282228a` | **VERIFIED** |  |
| NS.c.ponto_exato | prova | `ATK.UnifiedObligations.ns_ponto_exato` | `atk-kernel/ATK/UnifiedObligations.lean:142` @`282228a` | **VERIFIED** |  |
| NS.c.regime_acima | prova | `ATK.UnifiedObligations.ns_regime_acima` | `atk-kernel/ATK/UnifiedObligations.lean:156` @`282228a` | **VERIFIED** |  |
| NS.c.taxa_leray | prova | `ATK.NSExplosao.taxa_leray` | `atk-kernel/ATK/NSExplosao.lean:33` @`282228a` | **VERIFIED** |  |
| NS.c.depende_modelo | prova | `ATK.FinalRoot.ns_depende_do_modelo` | `atk-kernel/ATK/FinalRoot.lean:139` @`282228a` | **VERIFIED** |  |
| w_NS.F1 | equivalência | `ATK.SubelosOutros.ns_iff` | `atk-kernel/ATK/SubelosOutros.lean:33` @`282228a` | **VERIFIED** |  |
| YM.c.clay_nucleo | redução | `ATK.YMOficial.clay_implica_nucleo` | `atk-kernel/ATK/YMOficial.lean:158` @`282228a` | **VERIFIED** |  |
| YM.c.trivial | prova | `ATK.YMOficial.trivial_nao_e_nao_trivial` | `atk-kernel/ATK/YMOficial.lean:203` @`282228a` | **VERIFIED** |  |
| w_YM.F1 | equivalência | `ATK.SubelosOutros.ym_iff` | `atk-kernel/ATK/SubelosOutros.lean:80` @`282228a` | **VERIFIED** |  |
| BSD.c.posto | equivalência | `ATK.LigacaoBSD.posto_iff` | `atk-kernel/ATK/LigacaoBSD.lean:111` @`282228a` | **VERIFIED** |  |
| BSD.c.zero_posto | equivalência | `ATK.LigacaoBSD.zero_iff_posto_pos` | `atk-kernel/ATK/LigacaoBSD.lean:71` @`282228a` | **VERIFIED** |  |
| BSD.c.full | equivalência | `ATK.BSDRefinada.bsdFull_iff` | `atk-kernel/ATK/BSDRefinada.lean:293` @`282228a` | **VERIFIED** |  |
| BSD.c.E32 | equivalência | `ATK.BSDRefinada.formula_E32_iff` | `atk-kernel/ATK/BSDRefinada.lean:318` @`282228a` | **VERIFIED** |  |
| BSD.c.tamagawa | prova | `ATK.BSDRefinada.tamagawa_eq_prod` | `atk-kernel/ATK/BSDRefinada.lean:118` @`282228a` | **VERIFIED** |  |
| BSD.c.hasse_weil_mod | redução | `ATK.IntegracaoFCBSDMW.hasseWeilQ_de_modularidade` | `atk-kernel/ATK/IntegracaoFCBSDMW.lean:37` @`282228a` | **VERIFIED** |  |
| w_BSD.F1 | equivalência | `ATK.SubelosOutros.bsd_iff` | `atk-kernel/ATK/SubelosOutros.lean:89` @`282228a` | **VERIFIED** |  |
| Hodge.c.cl_zero | equivalência | `ATK.HodgeOficial.hodge_cl_zero_iff` | `atk-kernel/ATK/HodgeOficial.lean:123` @`282228a` | **VERIFIED** |  |
| w_Hodge.F1 | equivalência | `ATK.SubelosOutros.hodge_iff` | `atk-kernel/ATK/SubelosOutros.lean:104` @`282228a` | **VERIFIED** |  |
| Beal.c.caixas | equivalência | `ATK.UnifiedObligations.beal_iff_caixas` | `atk-kernel/ATK/UnifiedObligations.lean:113` @`282228a` | **VERIFIED** |  |
| Beal.c.de_caixas | redução | `ATK.ObligationChains.beal_de_caixas` | `atk-kernel/ATK/ObligationChains.lean:106` @`282228a` | **VERIFIED** |  |
| Beal.c.caixa4 | habitante | `ATK.ObligationChains.caixa4` | `atk-kernel/ATK/ObligationChains.lean:128` @`282228a` | **VERIFIED** |  |
| Beal.c.descida | equivalência | `ATK.BealFermatDescent.beal_iff_residual_descida` | `atk-kernel/ATK/BealFermatDescent.lean:75` @`282228a` | **VERIFIED** |  |
| Beal.c.residual | redução | `ATK.BealCompleto.residual_de_beal` | `atk-kernel/ATK/BealCompleto.lean:71` @`282228a` | **VERIFIED** |  |
| Beal.c.pi01 | prova | `ATK.LogicaClassica.beal_pi01` | `atk-kernel/ATK/LogicaClassica.lean:68` @`282228a` | **VERIFIED** |  |
| Beal.c.falso_certificado | critério de refutação | `ATK.LogicaClassica.beal_falso_certificado` | `atk-kernel/ATK/LogicaClassica.lean:72` @`282228a` | **VERIFIED** |  |
| Beal.c.frey_mw | prova | `ATK.PonteFreyMW.equacao_frey_mw` | `atk-kernel/ATK/PonteFreyMW.lean:79` @`282228a` | **VERIFIED** |  |
| Beal.c.kummer_lado | prova | `ATK.KummerBernoulli.ladoBernoulli_31` | `atk-kernel/ATK/KummerBernoulli.lean:656` @`282228a` | **VERIFIED** |  |
| Beal.c.irregular_37 | prova | `ATK.KummerBernoulli.irregular_37` | `atk-kernel/ATK/KummerBernoulli.lean:680` @`282228a` | **VERIFIED** |  |
| Beal.c.kummer | redução | `ATK.KummerBernoulli.bealFor_mdc_kummer` | `atk-kernel/ATK/KummerBernoulli.lean:692` @`282228a` | **VERIFIED** |  |
| w_Beal.F1 | equivalência | `ATK.BealPartial.beal_iff_forall_bealFor` | `atk-kernel/ATK/BealPartial.lean:76` @`282228a` | **VERIFIED** |  |
| w_Beal.F2 | equivalência | `ATK.UnifiedObligations.beal_iff_caixas` | `atk-kernel/ATK/UnifiedObligations.lean:113` @`282228a` | **VERIFIED** |  |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `MCore.Terminal.FINAL_ROOT_CLASSICAL` | `atk-kernel/ATK/TerminalObligationAudit.lean:14` @`282228a` | VERIFIED |
| `Filter.Tendsto` | Mathlib/Lean core | VERIFIED |
| `ATK.ConvergenceLedger.ObState` | `atk-kernel/ATK/ConvergenceLedger.lean:33` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.Evidence` | `atk-kernel/ATK/ConvergenceLedger.lean:130` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.Ledger` | `atk-kernel/ATK/ConvergenceLedger.lean:138` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.Ledger.promote` | `atk-kernel/ATK/ConvergenceLedger.lean:167` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.Ledger.refute` | `atk-kernel/ATK/ConvergenceLedger.lean:171` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.Side` | `atk-kernel/ATK/ConvergenceLedger.lean:53` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.Closed` | `atk-kernel/ATK/ConvergenceLedger.lean:59` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.TerminalCertificate` | `atk-kernel/ATK/ConvergenceLedger.lean:401` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.TerminalCertificate.toFinalRoot` | `atk-kernel/ATK/ConvergenceLedger.lean:417` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.FINAL_ROOT` | `atk-kernel/ATK/ConvergenceLedger.lean:371` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.classical_spec_trivial` | `atk-kernel/ATK/ConvergenceLedger.lean:394` @`282228a` | VERIFIED |
| `MCore.Terminal.TerminalWitness` | `atk-kernel/ATK/TerminalObligationAudit.lean:13` @`282228a` | VERIFIED |
| `MCore.Terminal.seteEnunciados` | `atk-kernel/ATK/TerminalObligationAudit.lean:38` @`282228a` | VERIFIED |
| `MCore.Terminal.seteEnunciadosOS` | `atk-kernel/ATK/TerminalObligationAudit.lean:51` @`282228a` | VERIFIED |
| `MCore.Terminal.assembleSete` | `atk-kernel/ATK/TerminalObligationAudit.lean:105` @`282228a` | VERIFIED |
| `ATK.EnunciadosOficiais.RH` | `atk-kernel/ATK/EnunciadosOficiais.lean:27` @`282228a` | PROOF_REQUIRED |
| `ATK.EnunciadosOficiais.PNP` | `atk-kernel/ATK/EnunciadosOficiais.lean:36` @`282228a` | PROOF_REQUIRED |
| `ATK.EnunciadosOficiais.NS` | `atk-kernel/ATK/EnunciadosOficiais.lean:33` @`282228a` | PROOF_REQUIRED |
| `ATK.EnunciadosOficiais.BSD` | `atk-kernel/ATK/EnunciadosOficiais.lean:39` @`282228a` | PROOF_REQUIRED |
| `ATK.EnunciadosOficiais.Hodge` | `atk-kernel/ATK/EnunciadosOficiais.lean:42` @`282228a` | WITNESS_REQUIRED |
| `ATK.EnunciadosOficiais.Beal` | `atk-kernel/ATK/EnunciadosOficiais.lean:30` @`282228a` | PROOF_REQUIRED |
| `MCore.Terminal.obrigacoes` | `atk-kernel/ATK/TerminalObligationAudit.lean:70` @`282228a` | VERIFIED |
| `ATK.Coexistence.Conflict` | `atk-kernel/ATK/Coexistence.lean:38` @`282228a` | VERIFIED |
| `ATK.Coexistence.Conflict.symm` | `atk-kernel/ATK/Coexistence.lean:60` @`282228a` | VERIFIED |
| `ATK.Coexistence.Conflict.transfer` | `atk-kernel/ATK/Coexistence.lean:69` @`282228a` | VERIFIED |
| `ATK.Coexistence.Conflict.and` | `atk-kernel/ATK/Coexistence.lean:73` @`282228a` | VERIFIED |
| `ATK.Coexistence.Conflict.strengthen` | `atk-kernel/ATK/Coexistence.lean:64` @`282228a` | VERIFIED |
| `ATK.Coexistence.reducao_residual` | `atk-kernel/ATK/Coexistence.lean:85` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.Frontier.side` | `atk-kernel/ATK/ConvergenceLedger.lean:269` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.Frontier.side_closed` | `atk-kernel/ATK/ConvergenceLedger.lean:273` @`282228a` | VERIFIED |
| `ATK.Coexistence.UnifiedTheorem` | `atk-kernel/ATK/Coexistence.lean:118` @`282228a` | VERIFIED |
| `ATK.Coexistence.Unified` | `atk-kernel/ATK/Coexistence.lean:139` @`282228a` | VERIFIED |
| `ATK.Coexistence.MathSpec` | `atk-kernel/ATK/Coexistence.lean:163` @`282228a` | VERIFIED |
| `ATK.Coexistence.FINAL_ROOT_MATH` | `atk-kernel/ATK/Coexistence.lean:177` @`282228a` | VERIFIED |
| `ATK.Coexistence.final_root_math_residuos` | `atk-kernel/ATK/Coexistence.lean:181` @`282228a` | VERIFIED |
| `ATK.Coexistence.math_vacuo_sem_especificacao` | `atk-kernel/ATK/Coexistence.lean:212` @`282228a` | VERIFIED |
| `ATK.Coexistence.unificadoRH` | `atk-kernel/ATK/Coexistence.lean:222` @`282228a` | VERIFIED |
| `ATK.Coexistence.unificadoBeal` | `atk-kernel/ATK/Coexistence.lean:232` @`282228a` | VERIFIED |
| `ATK.Coexistence.finalRootMathParcial` | `atk-kernel/ATK/Coexistence.lean:259` @`282228a` | VERIFIED |
| `ATK.Coexistence.specSeteParcial` | `atk-kernel/ATK/Coexistence.lean:252` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.V4` | `atk-kernel/ATK/ConvergenceLedger.lean:284` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.Entails` | `atk-kernel/ATK/ConvergenceLedger.lean:305` @`282228a` | VERIFIED |
| `ATK.Coexistence.math_to_classical` | `atk-kernel/ATK/Coexistence.lean:189` @`282228a` | VERIFIED |
| `ATK.Coexistence.Correspondencia` | `atk-kernel/ATK/Coexistence.lean:207` @`282228a` | VERIFIED |
| `ATK.ObligationChains.elosAbertos` | `atk-kernel/ATK/ObligationChains.lean:171` @`282228a` | VERIFIED |
| `ATK.ObligationChains.nao_rh_de_menor` | `atk-kernel/ATK/ObligationChains.lean:48` @`282228a` | VERIFIED |
| `ATK.EnunciadosOficiais.sete_refutado` | `atk-kernel/ATK/EnunciadosOficiais.lean:95` @`282228a` | VERIFIED |
| `ATK.MapaLacunas.rh_edrei` | `atk-kernel/ATK/MapaLacunas.lean:41` @`282228a` | VERIFIED |
| `ATK.ObligationChains.testemunhaFinalRoot` | `atk-kernel/ATK/ObligationChains.lean:153` @`282228a` | VERIFIED |
| `ATK.EnunciadosOficiais.sete_condicional` | `atk-kernel/ATK/EnunciadosOficiais.lean:86` @`282228a` | VERIFIED |
| `ATK.TerminalWitnesses.Witnesses` | `atk-kernel/ATK/TerminalWitnesses.lean:8` @`282228a` | VERIFIED |
| `ATK.TerminalWitnesses.assemble` | `atk-kernel/ATK/TerminalWitnesses.lean:18` @`282228a` | VERIFIED |
| `ATK.TerminalWitnesses.terminal` | `atk-kernel/ATK/TerminalWitnesses.lean:23` @`282228a` | VERIFIED |
| `ATK.PonteNS.EnstrofiaGlobal` | `atk-kernel/ATK/PonteNS.lean:33` @`282228a` | VERIFIED |
| `ATK.ResiduoYM.OSConverse` | `atk-kernel/ATK/ResiduoYM.lean:31` @`282228a` | PROOF_REQUIRED |
| `ATK.UnifiedObligations.bealCaixa_anti` | `atk-kernel/ATK/UnifiedObligations.lean:108` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.PiOneRoute.ind_tendsto` | `atk-kernel/ATK/ConvergenceLedger.lean:237` @`282228a` | VERIFIED |
| `ATK.BealCaixasReflexao.chk_correto` | `atk-kernel/ATK/BealCaixasReflexao.lean:16` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.BealCaixasReflexao.chk` | `atk-kernel/ATK/BealCaixasReflexao.lean:8` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.BealCaixasReflexao.caixa10` | `atk-kernel/ATK/BealCaixasReflexao.lean:170` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.LogicaClassica.pi01_falso_certificado` | `atk-kernel/ATK/LogicaClassica.lean:39` @`282228a` | VERIFIED |
| `ATK.LogicaClassica.certificado_refuta` | `atk-kernel/ATK/LogicaClassica.lean:46` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.UnifiedRoute` | `atk-kernel/ATK/ConvergenceLedger.lean:179` @`282228a` | VERIFIED |
| `ATK.TruncamentoCauda.Decomposicao` | `atk-kernel/ATK/TruncamentoCauda.lean:31` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.LogarithmicLoss.lower` | `atk-kernel/ATK/LogarithmicLoss.lean:6` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.LogarithmicLoss.upper` | `atk-kernel/ATK/LogarithmicLoss.lean:13` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.LogarithmicLoss.telescoping` | `atk-kernel/ATK/LogarithmicLoss.lean:16` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.DiscreteLoss.product_reconstruction` | `atk-kernel/ATK/DiscreteLoss.lean:10` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.SymmetricDissipation.lower` | `atk-kernel/ATK/SymmetricDissipation.lean:6` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.SymmetricDissipation.upper` | `atk-kernel/ATK/SymmetricDissipation.lean:11` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.CompressionFoundation.contraction` | `atk-kernel/ATK/CompressionFoundation.lean:5` @`282228a` | VERIFIED |
| `ATK.CompressionFoundation.obstruction` | `atk-kernel/ATK/CompressionFoundation.lean:17` @`282228a` | VERIFIED |
| `ATK.ZeroInfinityDuality.bilateral` | `atk-kernel/ATK/ZeroInfinityDuality.lean:12` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ArithmeticClosure.residue_period` | `atk-kernel/ATK/ArithmeticClosure.lean:12` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ArithmeticClosure.finite_weight` | `atk-kernel/ATK/ArithmeticClosure.lean:22` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.EnunciadosOficiais.rh_refutacao` | `atk-kernel/ATK/EnunciadosOficiais.lean:77` @`282228a` | VERIFIED |
| `ATK.HerancaRH` | `atk-kernel/ATK/HerancaRH.lean:1` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ObligationChains.RH_Edrei` | `atk-kernel/ATK/ObligationChains.lean:39` @`282228a` | CLOSED_MATH |
| `ATK.ObligationChains.rh_iff_tn` | `atk-kernel/ATK/ObligationChains.lean:45` @`282228a` | VERIFIED |
| `ATK.ObligationChains.nao_rh_de_janela` | `atk-kernel/ATK/ObligationChains.lean:86` @`282228a` | VERIFIED |
| `ATK.ObligationChains.dinf_iff_tn` | `atk-kernel/ATK/ObligationChains.lean:98` @`282228a` | VERIFIED |
| `ATK.JanelasOrdemK.nao_rh_de_janelaK` | `atk-kernel/ATK/JanelasOrdemK.lean:46` @`282228a` | VERIFIED |
| `ATK.ObligationChains.RH_TN` | `atk-kernel/ATK/ObligationChains.lean:34` @`282228a` | PROOF_REQUIRED |
| `ATK.ObligationChains.RH_CD3` | `atk-kernel/ATK/ObligationChains.lean:83` @`282228a` | PROOF_REQUIRED |
| `ATK.JanelasOrdemK.RH_CDk` | `atk-kernel/ATK/JanelasOrdemK.lean:51` @`282228a` | PROOF_REQUIRED |
| `ATK.JanelasOrdemK.rh_cdk_de_tn` | `atk-kernel/ATK/JanelasOrdemK.lean:53` @`282228a` | VERIFIED |
| `ATK.ObligationChains.RH_DInf` | `atk-kernel/ATK/ObligationChains.lean:93` @`282228a` | PROOF_REQUIRED |
| `ATK.ZerosTruncados.ZeroForaDaLinha` | `atk-kernel/ATK/ZerosTruncados.lean:143` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ZerosTruncados.naoRH_iff` | `atk-kernel/ATK/ZerosTruncados.lean:146` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.UnifiedObligations.rh_prova_de_cota` | `atk-kernel/ATK/UnifiedObligations.lean:72` @`282228a` | VERIFIED |
| `ATK.UnifiedObligations.rh_lado_prova` | `atk-kernel/ATK/UnifiedObligations.lean:46` @`282228a` | VERIFIED |
| `ATK.UnifiedObligations.rh_lado_refutacao` | `atk-kernel/ATK/UnifiedObligations.lean:49` @`282228a` | VERIFIED |
| `ATK.UnifiedObligations.rh_refutacao_de_margem` | `atk-kernel/ATK/UnifiedObligations.lean:65` @`282228a` | VERIFIED |
| `ATK.ZeroDeviation.M_le` | `atk-kernel/ATK/ZeroDeviation.lean:51` @`282228a` | VERIFIED |
| `ATK.ZeroDeviation.M_mono` | `atk-kernel/ATK/ZeroDeviation.lean:61` @`282228a` | VERIFIED |
| `ATK.ZeroDeviation.M_zero_iff_linha` | `atk-kernel/ATK/ZeroDeviation.lean:83` @`282228a` | VERIFIED |
| `ATK.ZeroDeviation.testemunha_finita` | `atk-kernel/ATK/ZeroDeviation.lean:76` @`282228a` | VERIFIED |
| `ATK.ZeroDeviation.fora_da_linha_de_Minf` | `atk-kernel/ATK/ZeroDeviation.lean:102` @`282228a` | VERIFIED |
| `riemannZeta` | Mathlib/Lean core | VERIFIED |
| `ATK.RHEnergyAlgebra.detJ_nonpos` | `atk-kernel/ATK/RHEnergyAlgebra.lean:41` @`282228a` | VERIFIED |
| `ATK.RHEnergyAlgebra.detJ_zero_iff` | `atk-kernel/ATK/RHEnergyAlgebra.lean:45` @`282228a` | VERIFIED |
| `ATK.RHEnergyAlgebra.det_hessiana` | `atk-kernel/ATK/RHEnergyAlgebra.lean:95` @`282228a` | VERIFIED |
| `ATK.ZerosTruncados.P` | `atk-kernel/ATK/ZerosTruncados.lean:69` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ZerosTruncados.T` | `atk-kernel/ATK/ZerosTruncados.lean:72` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ZerosTruncados.decomposicao` | `atk-kernel/ATK/ZerosTruncados.lean:74` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ZerosTruncados.cauda_no_zero` | `atk-kernel/ATK/ZerosTruncados.lean:78` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ZerosTruncados.zero_truncado_re_ge_one` | `atk-kernel/ATK/ZerosTruncados.lean:82` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ZerosTruncados.zero_truncado_re_nonpos` | `atk-kernel/ATK/ZerosTruncados.lean:87` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ZerosTruncados.cauda_zeroP2` | `atk-kernel/ATK/ZerosTruncados.lean:134` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.QuebraNaoRH.cota_no_zero_truncado` | `atk-kernel/ATK/QuebraNaoRH.lean:59` @`282228a` | VERIFIED |
| `ATK.QuebraNaoRH.indicio_vira_zero` | `atk-kernel/ATK/QuebraNaoRH.lean:66` @`282228a` | VERIFIED |
| `ATK.QuebraNaoRH.rh_limite_na_linha` | `atk-kernel/ATK/QuebraNaoRH.lean:74` @`282228a` | VERIFIED |
| `ATK.CertificadosZeta.PrimeiroZero` | `atk-kernel/ATK/CertificadosZeta.lean:70` @`282228a` | VERIFIED |
| `ATK.CertificadosZeta.cauda_C` | `atk-kernel/ATK/CertificadosZeta.lean:87` @`282228a` | VERIFIED |
| `ATK.CertificadosZeta.cC_longe_da_linha` | `atk-kernel/ATK/CertificadosZeta.lean:104` @`282228a` | VERIFIED |
| `ATK.ZeroInfinito.ordem_C` | `atk-kernel/ATK/ZeroInfinito.lean:202` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.GramSchur.rh_iff_soma_schur` | `atk-kernel/ATK/GramSchur.lean:188` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.GramSchur.rh_iff_log_diverge` | `atk-kernel/ATK/GramSchur.lean:257` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.GramSchur.DN_telescopia` | `atk-kernel/ATK/GramSchur.lean:180` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.GramSchur.rh_de_minorante_blocos` | `atk-kernel/ATK/GramSchur.lean:215` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.SubelosRH.Z_um` | `atk-kernel/ATK/SubelosRH.lean:39` @`282228a` | CLOSED_MATH |
| `ATK.SubelosRH.largura_c` | `atk-kernel/ATK/SubelosRH.lean:97` @`282228a` | CLOSED_MATH |
| `ATK.ZetaRetangulo.riemannAte_raiz` | `atk-kernel/ATK/ZetaRetangulo.lean:180` @`282228a` | CLOSED_MATH |
| `ATK.SubelosRH.E_maior_que_um` | `atk-kernel/ATK/SubelosRH.lean:148` @`282228a` | CLOSED_MATH |
| `ATK.GramSchur.DN_succ` | `atk-kernel/ATK/GramSchur.lean:170` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.GramSchur.log_telescopia` | `atk-kernel/ATK/GramSchur.lean:243` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.LigacaoPNP.par_injective` | `atk-kernel/ATK/LigacaoPNP.lean:82` @`282228a` | VERIFIED |
| `ATK.LigacaoPNP.vazio_em_P` | `atk-kernel/ATK/LigacaoPNP.lean:167` @`282228a` | VERIFIED |
| `ATK.LigacaoPNP.univ_em_P` | `atk-kernel/ATK/LigacaoPNP.lean:171` @`282228a` | VERIFIED |
| `ATK.LigacaoPNP.vazio_em_NP` | `atk-kernel/ATK/LigacaoPNP.lean:175` @`282228a` | VERIFIED |
| `ATK.LigacaoPNP.univ_em_NP` | `atk-kernel/ATK/LigacaoPNP.lean:179` @`282228a` | VERIFIED |
| `ATK.PemPpoly.p_ne_np_de_cotas_sem_ponte` | `atk-kernel/ATK/PemPpoly.lean:774` @`282228a` | VERIFIED |
| `ATK.Conditional.PvsNP.SATNotInP` | `atk-kernel/ATK/Conditional/PvsNP.lean:44` @`282228a` | OPEN_MATH |
| `ATK.LigacaoNS.SolucaoGlobal` | `atk-kernel/ATK/LigacaoNS.lean:87` @`282228a` | VERIFIED |
| `ATK.LigacaoNS.zero_admissivel` | `atk-kernel/ATK/LigacaoNS.lean:155` @`282228a` | VERIFIED |
| `ATK.LigacaoNS.zero_global` | `atk-kernel/ATK/LigacaoNS.lean:159` @`282228a` | VERIFIED |
| `ATK.LigacaoNS.id_nao_admissivel` | `atk-kernel/ATK/LigacaoNS.lean:172` @`282228a` | VERIFIED |
| `ATK.LigacaoNS.global_nao_trivial` | `atk-kernel/ATK/LigacaoNS.lean:213` @`282228a` | VERIFIED |
| `ATK.ObligationChains.NS_Desigualdade` | `atk-kernel/ATK/ObligationChains.lean:134` @`282228a` | PROOF_REQUIRED |
| `ATK.SubelosOutros.nsDado_zero` | `atk-kernel/ATK/SubelosOutros.lean:46` @`282228a` | CLOSED_MATH |
| `ATK.YMOficial.YMClay` | `atk-kernel/ATK/YMOficial.lean:151` @`282228a` | VERIFIED |
| `ATK.YMOS.CompactoSimples` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:112` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.YMOS.Schwinger` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:51` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.YMOS.LimiteContinuo` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:172` @`282228a` | PROOF_REQUIRED |
| `ATK.YMOS.OS1` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:61` @`282228a` | PROOF_REQUIRED |
| `ATK.YMOS.OS2` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:74` @`282228a` | PROOF_REQUIRED |
| `ATK.YMOS.OS3` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:66` @`282228a` | PROOF_REQUIRED |
| `ATK.YMOS.NaoGaussiana` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:102` @`282228a` | PROOF_REQUIRED |
| `ATK.YMOS.GapEuclidiano` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:83` @`282228a` | PROOF_REQUIRED |
| `ATK.EnunciadosOficiais.ym_nucleo` | `atk-kernel/ATK/EnunciadosOficiais.lean:71` @`282228a` | VERIFIED |
| `ATK.YMOS.schwingerRede` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:165` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.YMOS.densidade_um` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:193` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.Conditional.YangMills.YMModel` | `atk-kernel/ATK/Conditional/YangMills.lean:26` @`282228a` | PARAMETER_UNRESOLVED |
| `ATK.LigacaoBSD.Continuacao` | `atk-kernel/ATK/LigacaoBSD.lean:42` @`282228a` | VERIFIED |
| `ATK.LigacaoBSD.postoMW` | `atk-kernel/ATK/LigacaoBSD.lean:46` @`282228a` | VERIFIED |
| `ATK.LigacaoBSD.ClayBSD` | `atk-kernel/ATK/LigacaoBSD.lean:50` @`282228a` | VERIFIED |
| `ATK.BSDRefinada.fatorTamagawa_of_good` | `atk-kernel/ATK/BSDRefinada.lean:111` @`282228a` | VERIFIED |
| `ATK.BSDRefinada.cobordo_localmenteTrivial` | `atk-kernel/ATK/BSDRefinada.lean:258` @`282228a` | VERIFIED |
| `ATK.L4Base.E32` | `atk-kernel/ATK/L4Base.lean:105` @`282228a` | VERIFIED |
| `ATK.BSDRefinada.pontes_E32_iff` | `atk-kernel/ATK/BSDRefinada.lean:340` @`282228a` | VERIFIED |
| `ATK.BSDRefinada.refinedOpen_iff` | `atk-kernel/ATK/BSDRefinada.lean:311` @`282228a` | VERIFIED |
| `ATK.MordellWeilGeral.mordellWeil` | `atk-kernel/ATK/MordellWeilGeral.lean:277` @`282228a` | CLOSED_MATH |
| `ATK.IntegracaoFCBSDMW.mordellWeilQ` | `atk-kernel/ATK/IntegracaoFCBSDMW.lean:33` @`282228a` | CLOSED_MATH |
| `ATK.Conditional.BSD.RankOpen` | `atk-kernel/ATK/Conditional/BSD.lean:50` @`282228a` | OPEN_MATH |
| `ATK.HodgeOficial.VariedadeProjetivaLisa` | `atk-kernel/ATK/HodgeOficial.lean:55` @`282228a` | VERIFIED |
| `ATK.HodgeOficial.espacoProjetivo` | `atk-kernel/ATK/HodgeOficial.lean:50` @`282228a` | VERIFIED |
| `ATK.HodgeOficial.CiclosCodim` | `atk-kernel/ATK/HodgeOficial.lean:68` @`282228a` | VERIFIED |
| `ATK.HodgeOficial.hodgeOficial_iff_modelo` | `atk-kernel/ATK/HodgeOficial.lean:115` @`282228a` | VERIFIED |
| `ATK.HodgeAnalitico.PN` | `atk-kernel/ATK/HodgeAnalitico.lean:37` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.HodgeAnalitico.compactSpace_PN` | `atk-kernel/ATK/HodgeAnalitico.lean:101` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.HodgeAnalitico.t2Space_PN` | `atk-kernel/ATK/HodgeAnalitico.lean:197` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.HodgeAnalitico.Zeros` | `atk-kernel/ATK/HodgeAnalitico.lean:75` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.HodgeAnalitico.isClosed_zeros` | `atk-kernel/ATK/HodgeAnalitico.lean:86` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.HodgeAnalitico.XC` | `atk-kernel/ATK/HodgeAnalitico.lean:203` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.HodgeAnalitico.compactSpace_XC` | `atk-kernel/ATK/HodgeAnalitico.lean:206` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.HodgeCartas.carta` | `atk-kernel/ATK/HodgeCartas.lean:125` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.HodgeCartas.contDiffOn_transicao` | `atk-kernel/ATK/HodgeCartas.lean:168` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.HodgeCartas.isManifold_PN` | `atk-kernel/ATK/HodgeCartas.lean:179` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.Conditional.Hodge.HodgeModel` | `atk-kernel/ATK/Conditional/Hodge.lean:25` @`282228a` | PARAMETER_UNRESOLVED |
| `ATK.UnifiedObligations.rotaBeal` | `atk-kernel/ATK/UnifiedObligations.lean:122` @`282228a` | VERIFIED |
| `ATK.UnifiedObligations.O2_lado_refutacao` | `atk-kernel/ATK/UnifiedObligations.lean:131` @`282228a` | VERIFIED |
| `ATK.BealCompleto.residual_final_exemplos` | `atk-kernel/ATK/BealCompleto.lean:80` @`282228a` | VERIFIED |
| `ATK.BealFermatDescent.exemplos_descida` | `atk-kernel/ATK/BealFermatDescent.lean:99` @`282228a` | VERIFIED |
| `ATK.BealFermatDescent.exemplos_descida_novos` | `atk-kernel/ATK/BealFermatDescent.lean:107` @`282228a` | VERIFIED |
| `ATK.SubelosBeal.bealFor_mdc` | `atk-kernel/ATK/SubelosBeal.lean:23` @`282228a` | CLOSED_MATH |
| `ATK.SubelosBeal.caixa_ate_dez` | `atk-kernel/ATK/SubelosBeal.lean:52` @`282228a` | CLOSED_MATH |
| `ATK.SubelosBeal.bealFor_mdc_regular` | `atk-kernel/ATK/SubelosBeal.lean:38` @`282228a` | PROOF_REQUIRED |
| `ATK.ClosedMathReal.Lacunas` | `atk-kernel/ATK/ClosedMathReal.lean:52` @`282228a` | VERIFIED |

## 05-solucao-1-rh (11 páginas)


### Passos da rota (tabelas geradas do FINAL_ROOT)

| Elo | Papel | Lean | Local | Estado | Falta |
|---|---|---|---|---|---|
| RH.c.rh_iff_tn | equivalence | `ATK.MapaLacunas.rh_iff_tn` | `atk-kernel/ATK/MapaLacunas.lean:45` @`282228a` | **VERIFIED** |  |
| RH.c.rh_de_tn | reduction | `ATK.ObligationChains.rh_de_tn` | `atk-kernel/ATK/ObligationChains.lean:42` @`282228a` | **VERIFIED** |  |
| RH.c.tn_janela | reduction | `ATK.ObligationChains.tn_janela` | `atk-kernel/ATK/ObligationChains.lean:71` @`282228a` | **VERIFIED** |  |
| RH.c.tn_cd3 | reduction | `ATK.ObligationChains.tn_cd3` | `atk-kernel/ATK/ObligationChains.lean:75` @`282228a` | **VERIFIED** |  |
| RH.c.rh_de_dinf | reduction | `ATK.ObligationChains.rh_de_dinf` | `atk-kernel/ATK/ObligationChains.lean:95` @`282228a` | **VERIFIED** |  |
| RH.c.dinf_iff_tn | equivalence | `ATK.MapaLacunas.dinf_iff_tn` | `atk-kernel/ATK/MapaLacunas.lean:73` @`282228a` | **VERIFIED** |  |
| RH.c.nao_rh_de_menor | refutation criterion | `ATK.MapaLacunas.nao_rh_de_menor` | `atk-kernel/ATK/MapaLacunas.lean:49` @`282228a` | **VERIFIED** |  |
| RH.c.nao_rh_de_janela | refutation criterion | `ATK.MapaLacunas.nao_rh_de_janela` | `atk-kernel/ATK/MapaLacunas.lean:55` @`282228a` | **VERIFIED** |  |
| RH.c.nao_rh_de_janelaK | refutation criterion | `ATK.MapaLacunas.nao_rh_de_janelaK` | `atk-kernel/ATK/MapaLacunas.lean:60` @`282228a` | **VERIFIED** |  |
| RH.c.rh_iff_genero0 | equivalence | `ATK.XiCresc.rh_iff_genero0` | `atk-kernel/ATK/XiCrescimento.lean:350` @`282228a` | **VERIFIED** |  |
| RH.c.rh_iff_menores | equivalence | `ATK.XiCresc.rh_iff_menores` | `atk-kernel/ATK/XiCrescimento.lean:341` @`282228a` | **VERIFIED** |  |
| RH.c.vazio | equivalence | `ATK.ForaDaLinha.riemann_iff_vazio` | `atk-kernel/ATK/ForaDaLinha.lean:37` @`282228a` | **VERIFIED** |  |
| RH.c.DN | equivalence | `ATK.NecessidadeRH.rh_iff_DN` | `atk-kernel/ATK/NecessidadeRH.lean:396` @`282228a` | **VERIFIED** |  |
| RH.c.iInf_DN | equivalence | `ATK.NecessidadeRH.rh_iff_iInf_DN` | `atk-kernel/ATK/NecessidadeRH.lean:400` @`282228a` | **VERIFIED** |  |
| RH.c.DN_tendsto | proof | `ATK.RiemannConcrete.DN_tendsto_iInf` | `atk-kernel/ATK/RiemannConcrete.lean:70` @`282228a` | **VERIFIED** |  |
| RH.c.unificada | equivalence | `ATK.UnifiedObligations.rh_unificada` | `atk-kernel/ATK/UnifiedObligations.lean:52` @`282228a` | **VERIFIED** |  |
| RH.c.O1_limitada | equivalence | `ATK.UnifiedObligations.O1_iff_limitada` | `atk-kernel/ATK/UnifiedObligations.lean:82` @`282228a` | **VERIFIED** |  |
| RH.c.baez_duarte | equivalence | `ATK.BaezDuarteBridge.baezDuarteCriterion` | `atk-kernel/ATK/BaezDuarteBridge.lean:370` @`282228a` | **VERIFIED** |  |
| RH.c.bd_descarregado | discharge | `ATK.VarreduraHipoteses.bd_descarregado` | `atk-kernel/ATK/VarreduraHipoteses.lean:26` @`282228a` | **VERIFIED** |  |
| RH.c.energia_o | equivalence | `ATK.SetaDN.rh_iff_energia_o` | `atk-kernel/ATK/SetaDN.lean:118` @`282228a` | **VERIFIED** |  |
| RH.c.potencia_implica_rh | reduction | `ATK.SetaDN.potencia_implica_rh` | `atk-kernel/ATK/SetaDN.lean:52` @`282228a` | **VERIFIED** |  |
| RH.c.bloco_cota | proof | `ATK.RotaNaoSuavizada.bloco_cota` | `atk-kernel/ATK/RotaNaoSuavizada.lean:46` @`282228a` | **VERIFIED** |  |
| RH.c.cauda_abel | proof | `ATK.ResiduoMoebius.cauda_abel` | `atk-kernel/ATK/ResiduoMoebius.lean:212` @`282228a` | **VERIFIED** |  |
| RH.c.zero_vezes_infinito | proof | `ATK.CertificadosZeta.zero_vezes_infinito` | `atk-kernel/ATK/CertificadosZeta.lean:61` @`282228a` | **VERIFIED** |  |
| RH.c.quebra | proof | `ATK.QuebraNaoRH.quebra` | `atk-kernel/ATK/QuebraNaoRH.lean:28` @`282228a` | **VERIFIED** |  |
| RH.c.dinf_incond | equivalence | `ATK.Incondicionais.DInfinito.rh_iff_dInf_eq_zero` | `atk-kernel/ATK/Incondicionais.lean:37` @`282228a` | **VERIFIED** |  |
| RH.c.entradas_incond | equivalence | `ATK.Incondicionais.FechamentoO1.entradas_iff_rh` | `atk-kernel/ATK/Incondicionais.lean:38` @`282228a` | **VERIFIED** |  |
| RH.c.bd_incond | equivalence | `ATK.Incondicionais.RHConvergence.rh_iff_limit_zero_of_criterion` | `atk-kernel/ATK/Incondicionais.lean:39` @`282228a` | **VERIFIED** |  |
| w_RH.F1 | equivalence | `ATK.SubelosRH.rh_iff_Z` | `atk-kernel/ATK/SubelosRH.lean:63` @`282228a` | **VERIFIED** |  |
| w_RH.F2 | equivalence | `ATK.SubelosRH.rh_iff_largura` | `atk-kernel/ATK/SubelosRH.lean:104` @`282228a` | **VERIFIED** |  |
| w_RH.F3 | equivalence | `ATK.SubelosRH.rh_iff_RHAte` | `atk-kernel/ATK/SubelosRH.lean:81` @`282228a` | **VERIFIED** |  |
| w_RH.F4 | equivalence | `ATK.SubelosRH.rh_iff_E` | `atk-kernel/ATK/SubelosRH.lean:168` @`282228a` | **VERIFIED** |  |
| w_RH.F5 | reduction | `ATK.SubelosRH.rh_de_suaveLog` | `atk-kernel/ATK/SubelosRH.lean:133` @`282228a` | **VERIFIED** |  |
| RH.r.rh2_sem_genero | refutation | `ATK.ElosFortalecidos.rh2_sem_genero_refutado` | `atk-kernel/ATK/ElosFortalecidos.lean:64` @`282228a` | **REFUTED** |  |
| RH.r.rh4_finito | refutation | `ATK.ElosFortalecidos.rh4_finito_refutado` | `atk-kernel/ATK/ElosFortalecidos.lean:73` @`282228a` | **REFUTED** |  |
| RH.r.cd3_insuficiente | refutation | `ATK.RHCD3Insuficiente.cd3_nao_suficiente` | `atk-kernel/ATK/RHCD3Insuficiente.lean:71` @`282228a` | **REFUTED** |  |
| RH.r.logconcavidade | refutation | `ATK.XiTP.strict_logconcavity_not_sufficient_three` | `atk-kernel/ATK/XiTP.lean:371` @`282228a` | **REFUTED** |  |
| RH.r.logDerivPositivity | refutation | `ATK.Conditional.RiemannLogDerivative.LogDerivPositivity` | `atk-kernel/ATK/Conditional/RiemannLogDerivative.lean:150` @`282228a` | **REFUTED** |  |
| RH.r.potencia | refutation | `ATK.SetaDN.DecaiPotencia` | `atk-kernel/ATK/SetaDN.lean:41` @`282228a` | **REFUTED** |  |
| RH.r.uniforme | refutation | `ATK.SetaDN.uniforme_refutada` | `atk-kernel/ATK/SetaDN.lean:240` @`282228a` | **REFUTED** |  |
| RH.r.contracao | refutation | `ATK.FinalRoot.rota_contracao_morta` | `atk-kernel/ATK/FinalRoot.lean:133` @`282228a` | **REFUTED** |  |
| w_RH.F8.2 | proof | `ATK.SetaDN.potencia_refutada_de_piso` | `atk-kernel/ATK/SetaDN.lean:95` @`282228a` | **REFUTED** |  |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `ATK.ClosedMathReal` | `atk-kernel/ATK/ClosedMathReal.lean:1` @`282228a` | VERIFICATION_REQUIRED |
| `RiemannHypothesis` | Mathlib/Lean core | VERIFIED |
| `ATK.EnunciadosOficiais.RH` | `atk-kernel/ATK/EnunciadosOficiais.lean:27` @`282228a` | PROOF_REQUIRED |
| `ATK.EnunciadosOficiais.rh_refutacao` | `atk-kernel/ATK/EnunciadosOficiais.lean:77` @`282228a` | VERIFIED |
| `ATK.ObligationChains.RH_DInf` | `atk-kernel/ATK/ObligationChains.lean:93` @`282228a` | PROOF_REQUIRED |
| `ATK.GramSchur.DN_telescopia` | `atk-kernel/ATK/GramSchur.lean:180` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.GramSchur.rh_iff_soma_schur` | `atk-kernel/ATK/GramSchur.lean:188` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.GramSchur.rh_iff_log_diverge` | `atk-kernel/ATK/GramSchur.lean:257` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.GramSchur.rh_de_minorante_blocos` | `atk-kernel/ATK/GramSchur.lean:215` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ObligationChains.RH_Edrei` | `atk-kernel/ATK/ObligationChains.lean:39` @`282228a` | CLOSED_MATH |
| `ATK.FDEClosure.closedFDE_RH_Beal` | `atk-kernel/ATK/FDEClosure.lean:41` @`282228a` | VERIFIED |
| `ATK.FDEClosure.CLOSED_FDE` | `atk-kernel/ATK/FDEClosure.lean:36` @`282228a` | VERIFIED |
| `ATK.FDEClosure.closed_fde_nao_decide` | `atk-kernel/ATK/FDEClosure.lean:57` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.converging_never_closes` | `atk-kernel/ATK/ConvergenceLedger.lean:161` @`282228a` | VERIFIED |
| `ATK.ObligationChains.RH_TN` | `atk-kernel/ATK/ObligationChains.lean:34` @`282228a` | PROOF_REQUIRED |
| `ATK.ObligationChains.testemunhaFinalRoot` | `atk-kernel/ATK/ObligationChains.lean:153` @`282228a` | VERIFIED |
| `ATK.ObligationChains.RH_CD3` | `atk-kernel/ATK/ObligationChains.lean:83` @`282228a` | PROOF_REQUIRED |
| `ATK.JanelasOrdemK.RH_CDk` | `atk-kernel/ATK/JanelasOrdemK.lean:51` @`282228a` | PROOF_REQUIRED |
| `ATK.Conditional.Riemann.UniformLogBound` | `atk-kernel/ATK/Conditional/Riemann.lean:53` @`282228a` | PROOF_REQUIRED |
| `ATK.LogicaClassica.RH_Pi01` | `atk-kernel/ATK/LogicaClassica.lean:77` @`282228a` | PROOF_REQUIRED |
| `ATK.ClosedMathRotas.rota_lacuna_rh` | `atk-kernel/ATK/ClosedMathRotas.lean:76` @`282228a` | VERIFIED |
| `ATK.ClosedMathReal.lacuna_rh_iff` | `atk-kernel/ATK/ClosedMathReal.lean:102` @`282228a` | VERIFIED |
| `ATK.Hadamard.hadamard_tn` | `atk-kernel/ATK/HadamardGenero0.lean:931` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.Edrei.edrei_inteira` | `atk-kernel/ATK/EdreiInteira.lean:548` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.EsferaInversao.rh_iff_circulo` | `atk-kernel/ATK/EsferaInversao.lean:126` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.EsferaInversao.naoRH_iff_disco` | `atk-kernel/ATK/EsferaInversao.lean:140` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ZerosTruncados.naoRH_iff` | `atk-kernel/ATK/ZerosTruncados.lean:146` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ResiduoPontual.residualSq_serie` | `atk-kernel/ATK/ResiduoPontual.lean:234` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ResiduoPontual.DN_le_serie` | `atk-kernel/ATK/ResiduoPontual.lean:259` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ZeroInfinito.residuo_log_deriv` | `atk-kernel/ATK/ZeroInfinito.lean:177` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.SubelosRH.Z_um` | `atk-kernel/ATK/SubelosRH.lean:39` @`282228a` | CLOSED_MATH |
| `ATK.SubelosRH.largura_c` | `atk-kernel/ATK/SubelosRH.lean:97` @`282228a` | CLOSED_MATH |
| `ATK.ZetaRetangulo.riemannAte_raiz` | `atk-kernel/ATK/ZetaRetangulo.lean:180` @`282228a` | CLOSED_MATH |
| `ATK.SubelosRH.E_maior_que_um` | `atk-kernel/ATK/SubelosRH.lean:148` @`282228a` | CLOSED_MATH |
| `ATK.GramSchur.DN_succ` | `atk-kernel/ATK/GramSchur.lean:170` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.GramSchur.log_telescopia` | `atk-kernel/ATK/GramSchur.lean:243` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ClosedMathReal.Lacunas` | `atk-kernel/ATK/ClosedMathReal.lean:52` @`282228a` | VERIFIED |

## 05-solucao-2-pnp (5 páginas)


### Passos da rota (tabelas geradas do FINAL_ROOT)

| Elo | Papel | Lean | Local | Estado | Falta |
|---|---|---|---|---|---|
| PNP.c.sat_not_in_P | equivalence | `ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P` | `atk-kernel/ATK/Conditional/PvsNP.lean:62` @`282228a` | **VERIFIED** |  |
| PNP.c.modelo | equivalence | `ATK.EnunciadosOficiais.pnp_iff_modelo` | `atk-kernel/ATK/EnunciadosOficiais.lean:62` @`282228a` | **VERIFIED** |  |
| PNP.c.cook_levin | proof | `ATK.CookLevinNP.cookLevin` | `atk-kernel/ATK/CookLevinNP.lean:701` @`282228a` | **VERIFIED** |  |
| PNP.c.sat_em_NP | proof | `ATK.SATemNP.sat_em_NP_modelo` | `atk-kernel/ATK/SATemNP.lean:1304` @`282228a` | **VERIFIED** |  |
| PNP.c.P_sub_NP | proof | `ATK.ModeloPNP.P_sub_NP` | `atk-kernel/ATK/ModeloPNP.lean:236` @`282228a` | **VERIFIED** |  |
| PNP.c.ppoly | reduction | `ATK.PemPpoly.p_ne_np_de_naoPpoly` | `atk-kernel/ATK/PemPpoly.lean:771` @`282228a` | **VERIFIED** |  |
| PNP.c.shannon | proof | `ATK.Shannon.shannon` | `atk-kernel/ATK/Shannon.lean:114` @`282228a` | **VERIFIED** |  |
| PNP.c.depende_modelo | proof | `ATK.FinalRoot.pnp_depende_do_modelo` | `atk-kernel/ATK/FinalRoot.lean:151` @`282228a` | **VERIFIED** |  |
| w_PNP.F1 | equivalence | `ATK.SubelosOutros.pne_np_iff` | `atk-kernel/ATK/SubelosOutros.lean:61` @`282228a` | **VERIFIED** |  |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `ATK.ClosedMathReal` | `atk-kernel/ATK/ClosedMathReal.lean:1` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.EnunciadosOficiais.PNP` | `atk-kernel/ATK/EnunciadosOficiais.lean:36` @`282228a` | PROOF_REQUIRED |
| `ATK.ModeloPNP.modeloPNP` | `atk-kernel/ATK/ModeloPNP.lean:306` @`282228a` | VERIFIED |
| `ATK.Conditional.PvsNP.SATNotInP` | `atk-kernel/ATK/Conditional/PvsNP.lean:44` @`282228a` | OPEN_MATH |
| `ATK.FDEClosure.closed_fde_nao_decide` | `atk-kernel/ATK/FDEClosure.lean:57` @`282228a` | VERIFIED |
| `ATK.FDEClosure.CLOSED_FDE` | `atk-kernel/ATK/FDEClosure.lean:36` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.converging_never_closes` | `atk-kernel/ATK/ConvergenceLedger.lean:161` @`282228a` | VERIFIED |
| `ATK.ClosedMathRotas.rota_lacuna_pnp` | `atk-kernel/ATK/ClosedMathRotas.lean:87` @`282228a` | VERIFIED |
| `ATK.ClosedMathReal.lacuna_pnp_iff` | `atk-kernel/ATK/ClosedMathReal.lean:108` @`282228a` | VERIFIED |
| `ATK.ClosedMathReal.Lacunas` | `atk-kernel/ATK/ClosedMathReal.lean:52` @`282228a` | VERIFIED |

## 05-solucao-3-ns (6 páginas)


### Passos da rota (tabelas geradas do FINAL_ROOT)

| Elo | Papel | Lean | Local | Estado | Falta |
|---|---|---|---|---|---|
| NS.c.clay | equivalence | `ATK.EnunciadosOficiais.ns_iff_clay` | `atk-kernel/ATK/EnunciadosOficiais.lean:58` @`282228a` | **VERIFIED** |  |
| NS.c.clayA | equivalence | `ATK.LigacaoNS.clayA_iff` | `atk-kernel/ATK/LigacaoNS.lean:117` @`282228a` | **VERIFIED** |  |
| NS.c.criterio | proof | `ATK.NSCriterio.criterio` | `atk-kernel/ATK/NSCriterio.lean:228` @`282228a` | **VERIFIED** |  |
| NS.c.dado_pequeno | proof | `ATK.ObligationChains.ns_dado_pequeno` | `atk-kernel/ATK/ObligationChains.lean:141` @`282228a` | **VERIFIED** |  |
| NS.c.regime_abaixo | proof | `ATK.UnifiedObligations.ns_regime_abaixo` | `atk-kernel/ATK/UnifiedObligations.lean:149` @`282228a` | **VERIFIED** |  |
| NS.c.ponto_exato | proof | `ATK.UnifiedObligations.ns_ponto_exato` | `atk-kernel/ATK/UnifiedObligations.lean:142` @`282228a` | **VERIFIED** |  |
| NS.c.regime_acima | proof | `ATK.UnifiedObligations.ns_regime_acima` | `atk-kernel/ATK/UnifiedObligations.lean:156` @`282228a` | **VERIFIED** |  |
| NS.c.taxa_leray | proof | `ATK.NSExplosao.taxa_leray` | `atk-kernel/ATK/NSExplosao.lean:33` @`282228a` | **VERIFIED** |  |
| NS.c.depende_modelo | proof | `ATK.FinalRoot.ns_depende_do_modelo` | `atk-kernel/ATK/FinalRoot.lean:139` @`282228a` | **VERIFIED** |  |
| w_NS.F1 | equivalence | `ATK.SubelosOutros.ns_iff` | `atk-kernel/ATK/SubelosOutros.lean:33` @`282228a` | **VERIFIED** |  |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `ATK.ClosedMathReal` | `atk-kernel/ATK/ClosedMathReal.lean:1` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.EnunciadosOficiais.NS` | `atk-kernel/ATK/EnunciadosOficiais.lean:33` @`282228a` | PROOF_REQUIRED |
| `ATK.Conditional.NavierStokes.EnstrophyAPrioriBound` | `atk-kernel/ATK/Conditional/NavierStokes.lean:51` @`282228a` | OPEN_MATH |
| `ATK.Conditional.NavierStokes.ns_conditional` | `atk-kernel/ATK/Conditional/NavierStokes.lean:56` @`282228a` | VERIFIED |
| `ATK.FDEClosure.closed_fde_nao_decide` | `atk-kernel/ATK/FDEClosure.lean:57` @`282228a` | VERIFIED |
| `ATK.FDEClosure.CLOSED_FDE` | `atk-kernel/ATK/FDEClosure.lean:36` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.converging_never_closes` | `atk-kernel/ATK/ConvergenceLedger.lean:161` @`282228a` | VERIFIED |
| `ATK.ObligationChains.NS_Desigualdade` | `atk-kernel/ATK/ObligationChains.lean:134` @`282228a` | PROOF_REQUIRED |
| `ATK.ClosedMathRotas.rota_lacuna_ns` | `atk-kernel/ATK/ClosedMathRotas.lean:82` @`282228a` | VERIFIED |
| `ATK.SubelosOutros.nsDado_zero` | `atk-kernel/ATK/SubelosOutros.lean:46` @`282228a` | CLOSED_MATH |
| `ATK.ClosedMathReal.Lacunas` | `atk-kernel/ATK/ClosedMathReal.lean:52` @`282228a` | VERIFIED |

## 05-solucao-4-ym (6 páginas)


### Passos da rota (tabelas geradas do FINAL_ROOT)

| Elo | Papel | Lean | Local | Estado | Falta |
|---|---|---|---|---|---|
| YM.c.clay_nucleo | reduction | `ATK.YMOficial.clay_implica_nucleo` | `atk-kernel/ATK/YMOficial.lean:158` @`282228a` | **VERIFIED** |  |
| YM.c.trivial | proof | `ATK.YMOficial.trivial_nao_e_nao_trivial` | `atk-kernel/ATK/YMOficial.lean:203` @`282228a` | **VERIFIED** |  |
| w_YM.F1 | equivalence | `ATK.SubelosOutros.ym_iff` | `atk-kernel/ATK/SubelosOutros.lean:80` @`282228a` | **VERIFIED** |  |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `ATK.ClosedMathReal` | `atk-kernel/ATK/ClosedMathReal.lean:1` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.YMOS.YM_OS` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:184` @`282228a` | PROOF_REQUIRED |
| `ATK.YMOS.LimiteContinuo` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:172` @`282228a` | PROOF_REQUIRED |
| `ATK.YMOS.NaoGaussiana` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:102` @`282228a` | PROOF_REQUIRED |
| `ATK.YMOS.GapEuclidiano` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:83` @`282228a` | PROOF_REQUIRED |
| `ATK.ResiduoYM.OSConverse` | `atk-kernel/ATK/ResiduoYM.lean:31` @`282228a` | PROOF_REQUIRED |
| `ATK.FDEClosure.closed_fde_nao_decide` | `atk-kernel/ATK/FDEClosure.lean:57` @`282228a` | VERIFIED |
| `ATK.FDEClosure.CLOSED_FDE` | `atk-kernel/ATK/FDEClosure.lean:36` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.converging_never_closes` | `atk-kernel/ATK/ConvergenceLedger.lean:161` @`282228a` | VERIFIED |
| `ATK.Conditional.YangMills.YMModel` | `atk-kernel/ATK/Conditional/YangMills.lean:26` @`282228a` | PARAMETER_UNRESOLVED |
| `ATK.YMOS.OS1` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:61` @`282228a` | PROOF_REQUIRED |
| `ATK.YMOS.OS2` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:74` @`282228a` | PROOF_REQUIRED |
| `ATK.YMOS.OS3` | `atk-kernel/ATK/YMOsterwalderSchrader.lean:66` @`282228a` | PROOF_REQUIRED |
| `ATK.ClosedMathRotas.rota_lacuna_ym` | `atk-kernel/ATK/ClosedMathRotas.lean:107` @`282228a` | VERIFIED |
| `ATK.ClosedMathReal.Lacunas` | `atk-kernel/ATK/ClosedMathReal.lean:52` @`282228a` | VERIFIED |

## 05-solucao-5-bsd (5 páginas)


### Passos da rota (tabelas geradas do FINAL_ROOT)

| Elo | Papel | Lean | Local | Estado | Falta |
|---|---|---|---|---|---|
| BSD.c.posto | equivalence | `ATK.LigacaoBSD.posto_iff` | `atk-kernel/ATK/LigacaoBSD.lean:111` @`282228a` | **VERIFIED** |  |
| BSD.c.zero_posto | equivalence | `ATK.LigacaoBSD.zero_iff_posto_pos` | `atk-kernel/ATK/LigacaoBSD.lean:71` @`282228a` | **VERIFIED** |  |
| BSD.c.full | equivalence | `ATK.BSDRefinada.bsdFull_iff` | `atk-kernel/ATK/BSDRefinada.lean:293` @`282228a` | **VERIFIED** |  |
| BSD.c.E32 | equivalence | `ATK.BSDRefinada.formula_E32_iff` | `atk-kernel/ATK/BSDRefinada.lean:318` @`282228a` | **VERIFIED** |  |
| BSD.c.tamagawa | proof | `ATK.BSDRefinada.tamagawa_eq_prod` | `atk-kernel/ATK/BSDRefinada.lean:118` @`282228a` | **VERIFIED** |  |
| BSD.c.hasse_weil_mod | reduction | `ATK.IntegracaoFCBSDMW.hasseWeilQ_de_modularidade` | `atk-kernel/ATK/IntegracaoFCBSDMW.lean:37` @`282228a` | **VERIFIED** |  |
| w_BSD.F1 | equivalence | `ATK.SubelosOutros.bsd_iff` | `atk-kernel/ATK/SubelosOutros.lean:89` @`282228a` | **VERIFIED** |  |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `ATK.ClosedMathReal` | `atk-kernel/ATK/ClosedMathReal.lean:1` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.EnunciadosOficiais.BSD` | `atk-kernel/ATK/EnunciadosOficiais.lean:39` @`282228a` | PROOF_REQUIRED |
| `ATK.MordellWeilGeral.mordellWeil` | `atk-kernel/ATK/MordellWeilGeral.lean:277` @`282228a` | CLOSED_MATH |
| `ATK.ClosedMathRotas.rota_lacuna_bsd_sem_mw` | `atk-kernel/ATK/ClosedMathRotas.lean:97` @`282228a` | VERIFIED |
| `ATK.Conditional.BSD.RankOpen` | `atk-kernel/ATK/Conditional/BSD.lean:50` @`282228a` | OPEN_MATH |
| `ATK.FDEClosure.closed_fde_nao_decide` | `atk-kernel/ATK/FDEClosure.lean:57` @`282228a` | VERIFIED |
| `ATK.FDEClosure.CLOSED_FDE` | `atk-kernel/ATK/FDEClosure.lean:36` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.converging_never_closes` | `atk-kernel/ATK/ConvergenceLedger.lean:161` @`282228a` | VERIFIED |
| `ATK.IntegracaoFCBSDMW.mordellWeilQ` | `atk-kernel/ATK/IntegracaoFCBSDMW.lean:33` @`282228a` | CLOSED_MATH |
| `ATK.ClosedMathReal.Lacunas` | `atk-kernel/ATK/ClosedMathReal.lean:52` @`282228a` | VERIFIED |

## 05-solucao-6-hodge (5 páginas)


### Passos da rota (tabelas geradas do FINAL_ROOT)

| Elo | Papel | Lean | Local | Estado | Falta |
|---|---|---|---|---|---|
| Hodge.c.cl_zero | equivalence | `ATK.HodgeOficial.hodge_cl_zero_iff` | `atk-kernel/ATK/HodgeOficial.lean:123` @`282228a` | **VERIFIED** |  |
| w_Hodge.F1 | equivalence | `ATK.SubelosOutros.hodge_iff` | `atk-kernel/ATK/SubelosOutros.lean:104` @`282228a` | **VERIFIED** |  |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `ATK.ClosedMathReal` | `atk-kernel/ATK/ClosedMathReal.lean:1` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.EnunciadosOficiais.Hodge` | `atk-kernel/ATK/EnunciadosOficiais.lean:42` @`282228a` | WITNESS_REQUIRED |
| `ATK.Conditional.Hodge.HodgeModel` | `atk-kernel/ATK/Conditional/Hodge.lean:25` @`282228a` | PARAMETER_UNRESOLVED |
| `ATK.HodgeOficial.ConstrucoesHodge` | `atk-kernel/ATK/HodgeOficial.lean:88` @`282228a` | WITNESS_REQUIRED |
| `ATK.HodgeAnalitico.compactSpace_XC` | `atk-kernel/ATK/HodgeAnalitico.lean:206` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.HodgeCartas.isManifold_PN` | `atk-kernel/ATK/HodgeCartas.lean:179` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.FDEClosure.closed_fde_nao_decide` | `atk-kernel/ATK/FDEClosure.lean:57` @`282228a` | VERIFIED |
| `ATK.FDEClosure.CLOSED_FDE` | `atk-kernel/ATK/FDEClosure.lean:36` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.converging_never_closes` | `atk-kernel/ATK/ConvergenceLedger.lean:161` @`282228a` | VERIFIED |
| `ATK.ClosedMathRotas.rota_lacuna_hodge` | `atk-kernel/ATK/ClosedMathRotas.lean:103` @`282228a` | VERIFIED |
| `ATK.HodgeAnalitico.t2Space_PN` | `atk-kernel/ATK/HodgeAnalitico.lean:197` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.ClosedMathReal.Lacunas` | `atk-kernel/ATK/ClosedMathReal.lean:52` @`282228a` | VERIFIED |

## 05-solucao-7-beal (7 páginas)


### Passos da rota (tabelas geradas do FINAL_ROOT)

| Elo | Papel | Lean | Local | Estado | Falta |
|---|---|---|---|---|---|
| Beal.c.caixas | equivalence | `ATK.UnifiedObligations.beal_iff_caixas` | `atk-kernel/ATK/UnifiedObligations.lean:113` @`282228a` | **VERIFIED** |  |
| Beal.c.de_caixas | reduction | `ATK.ObligationChains.beal_de_caixas` | `atk-kernel/ATK/ObligationChains.lean:106` @`282228a` | **VERIFIED** |  |
| Beal.c.caixa4 | inhabitant | `ATK.ObligationChains.caixa4` | `atk-kernel/ATK/ObligationChains.lean:128` @`282228a` | **VERIFIED** |  |
| Beal.c.descida | equivalence | `ATK.BealFermatDescent.beal_iff_residual_descida` | `atk-kernel/ATK/BealFermatDescent.lean:75` @`282228a` | **VERIFIED** |  |
| Beal.c.residual | reduction | `ATK.BealCompleto.residual_de_beal` | `atk-kernel/ATK/BealCompleto.lean:71` @`282228a` | **VERIFIED** |  |
| Beal.c.pi01 | proof | `ATK.LogicaClassica.beal_pi01` | `atk-kernel/ATK/LogicaClassica.lean:68` @`282228a` | **VERIFIED** |  |
| Beal.c.falso_certificado | refutation criterion | `ATK.LogicaClassica.beal_falso_certificado` | `atk-kernel/ATK/LogicaClassica.lean:72` @`282228a` | **VERIFIED** |  |
| Beal.c.frey_mw | proof | `ATK.PonteFreyMW.equacao_frey_mw` | `atk-kernel/ATK/PonteFreyMW.lean:79` @`282228a` | **VERIFIED** |  |
| Beal.c.kummer_lado | proof | `ATK.KummerBernoulli.ladoBernoulli_31` | `atk-kernel/ATK/KummerBernoulli.lean:656` @`282228a` | **VERIFIED** |  |
| Beal.c.irregular_37 | proof | `ATK.KummerBernoulli.irregular_37` | `atk-kernel/ATK/KummerBernoulli.lean:680` @`282228a` | **VERIFIED** |  |
| Beal.c.kummer | reduction | `ATK.KummerBernoulli.bealFor_mdc_kummer` | `atk-kernel/ATK/KummerBernoulli.lean:692` @`282228a` | **VERIFIED** |  |
| w_Beal.F1 | equivalence | `ATK.BealPartial.beal_iff_forall_bealFor` | `atk-kernel/ATK/BealPartial.lean:76` @`282228a` | **VERIFIED** |  |
| w_Beal.F2 | equivalence | `ATK.UnifiedObligations.beal_iff_caixas` | `atk-kernel/ATK/UnifiedObligations.lean:113` @`282228a` | **VERIFIED** |  |

### Outras declarações citadas no texto

| Lean | Local | Estado |
|---|---|---|
| `ATK.ClosedMathReal` | `atk-kernel/ATK/ClosedMathReal.lean:1` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.EnunciadosOficiais.Beal` | `atk-kernel/ATK/EnunciadosOficiais.lean:30` @`282228a` | PROOF_REQUIRED |
| `ATK.BealUniforme.sem_solucao_de_flt` | `atk-kernel/ATK/BealUniforme.lean:24` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.BealUniforme.beal_familia` | `atk-kernel/ATK/BealUniforme.lean:50` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.SubelosBeal.caixa_ate_dez` | `atk-kernel/ATK/SubelosBeal.lean:52` @`282228a` | CLOSED_MATH |
| `ATK.SubelosBeal.bealFor_mdc_regular` | `atk-kernel/ATK/SubelosBeal.lean:38` @`282228a` | PROOF_REQUIRED |
| `ATK.FDEClosure.closedFDE_RH_Beal` | `atk-kernel/ATK/FDEClosure.lean:41` @`282228a` | VERIFIED |
| `ATK.FDEClosure.CLOSED_FDE` | `atk-kernel/ATK/FDEClosure.lean:36` @`282228a` | VERIFIED |
| `ATK.FDEClosure.closed_fde_nao_decide` | `atk-kernel/ATK/FDEClosure.lean:57` @`282228a` | VERIFIED |
| `ATK.ConvergenceLedger.converging_never_closes` | `atk-kernel/ATK/ConvergenceLedger.lean:161` @`282228a` | VERIFIED |
| `ATK.ObligationChains.Beal_Caixas` | `atk-kernel/ATK/ObligationChains.lean:104` @`282228a` | PROOF_REQUIRED |
| `ATK.ObligationChains.testemunhaFinalRoot` | `atk-kernel/ATK/ObligationChains.lean:153` @`282228a` | VERIFIED |
| `ATK.ClosedMathRotas.rota_lacuna_beal` | `atk-kernel/ATK/ClosedMathRotas.lean:79` @`282228a` | VERIFIED |
| `ATK.ClosedMathReal.lacuna_beal_iff` | `atk-kernel/ATK/ClosedMathReal.lean:105` @`282228a` | VERIFIED |
| `ATK.BealCaixasReflexao.caixa10` | `atk-kernel/ATK/BealCaixasReflexao.lean:170` @`282228a` | VERIFICATION_REQUIRED |
| `ATK.SubelosBeal.bealFor_mdc` | `atk-kernel/ATK/SubelosBeal.lean:23` @`282228a` | CLOSED_MATH |
| `FermatLastTheorem` | Mathlib/Lean core | VERIFIED |
| `ATK.ClosedMathReal.Lacunas` | `atk-kernel/ATK/ClosedMathReal.lean:52` @`282228a` | VERIFIED |
