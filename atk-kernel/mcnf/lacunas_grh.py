# Gera registro/LACUNAS_GRH_LEAN.{json,md}: auditoria só de leitura de lsernau/grh-lean@72fead1 e
# correspondência de cada lacuna com o M-Core. Uso, da raiz do repo: python3 -I atk-kernel/mcnf/lacunas_grh.py .
import json, subprocess, sys
R = sys.argv[1]
def git(*a): return subprocess.run(["git","-C",R,*a],capture_output=True,text=True).stdout.strip()
def mc(commit, arquivo, teoremas, modulo):
    d = json.load(open(f"{R}/registro/KERNEL_DELTA.json"))["modulos"].get(modulo, {})
    h = d.get("historico", [])
    est = h[-1]["estado"] if h else "SEM_REGISTRO"
    return {"repo": "ShantiDraconis/M-Core", "arquivo": arquivo, "teoremas": teoremas, "commit_criacao": commit,
            "data_commit": git("log","-1","--format=%cI",commit), "ancestral_do_main": True,
            "modulo": modulo, "estado_kernel": est}
EXT = {"repo": "lsernau/grh-lean", "commit": "72fead102f663d5c7a407964a13dc0cf9d977207", "data_commit": "2026-11-25T12:38:07-08:00",
       "nota_historico": "o clone tem um único commit; não há histórico anterior para datar cada arquivo separadamente"}
def ext(arquivo, teorema, papel):
    return {**{k: EXT[k] for k in ("repo","commit","data_commit")}, "arquivo": "grh/src/" + arquivo, "teorema": teorema, "papel": papel}
L = [
 {"id": "LX-GRH-01", "lacuna": "Passagem do semiplano Re s > 1/2 sem zeros para os zeros na reta crítica, pela simetria s ↦ 1 − s",
  "deles": ext("New/Main.lean", "New.zeros_on_line, New.zeta_zeros_on_line", "resultado conhecido, último passo"),
  "seu": mc("cca5d4b5", "atk-kernel/ATK/ForaDaLinha.lean; atk-kernel/ATK/ZetaSimetria.lean",
            "ForaDaLinha.riemann_iff_vazio, ForaDaLinha.lado_direito; simetrias de ζ em ZetaSimetria", "ATK.ForaDaLinha"),
  "correspondencia": "parcial", "motivo": "o M-Core cobre só ζ; a rota externa cobre todas as L de Dirichlet",
  "obrigacao_propria": {"enunciado": "Para todo caráter de Dirichlet χ: se L(s, χ) não se anula em Re s > 1/2 (fora do polo), todo zero com 0 < Re s < 1 tem Re s = 1/2",
                        "estado": "PROOF_REQUIRED", "parte_ja_fechada": "caso ζ: VERIFIED (ForaDaLinha no kernel)"}},
 {"id": "LX-GRH-02", "lacuna": "Lema de Landau (forma de Pringsheim): transformada de uma f ≥ 0 que continua analiticamente converge até a singularidade",
  "deles": ext("Lib/Analytic/Landau.lean", "IsPolar.landau", "ferramenta"),
  "seu": mc("b7f16721", "atk-kernel/ATK/ZeroClasses/Unilateral.lean", "ZeroClasses.Unilateral.landau", "ATK.ZeroClasses.Unilateral"),
  "correspondencia": "parcial", "motivo": "mesmo princípio; a versão externa admite polos simples com resíduos dados, a do M-Core pede Φ holomorfa num disco",
  "obrigacao_propria": {"enunciado": "Landau para transformadas de f ≥ 0 com continuação meromorfa de polos simples em Re s > 0 e resíduos ≥ 0 no eixo real",
                        "estado": "PROOF_REQUIRED", "parte_ja_fechada": "versão holomorfa no disco: VERIFIED (Unilateral.landau)"}},
 {"id": "LX-GRH-03", "lacuna": "Critério unilateral: uma cota de um lado só para uma soma de primos com pesos exclui zeros à direita do expoente",
  "deles": ext("New/Reduction/Zeros/Criterion.lean", "New.LFunction_ne_zero_of_primeRemainder_le", "critério de entrada"),
  "seu": mc("b7f16721", "atk-kernel/ATK/ZeroClasses/Unilateral.lean; atk-kernel/ATK/ZeroClasses/PiUnilateral.lean",
            "semZeros_of_psi_le, semZeros_of_mertens_le, rh_iff_psi_le; semZeros_of_cimaTheta, semZeros_of_cimaPi", "ATK.ZeroClasses.Unilateral"),
  "correspondencia": "parcial", "motivo": "o M-Core usa ψ(N) − N, θ, π − Li e M para ζ; a rota externa usa Λ(n)(1 − (n/d)) em n ≡ 1 mod q₀, para toda L de Dirichlet módulo q₀ e para todos os primos d de uma classe",
  "obrigacao_propria": {"enunciado": "Cota de um lado para a soma de Λ(n)(1 − χ_d(n))(1/n − 1/x) em n ≡ 1 mod q, menos log x/φ(q) e a constante, com expoente β − 1, para todo primo d de uma classe ⇒ L(ρ, ψ) ≠ 0 em Re ρ > β para todo ψ mod q",
                        "estado": "PROOF_REQUIRED", "parte_ja_fechada": "caso ζ com ψ, θ, π − Li e M: VERIFIED (Unilateral, PiUnilateral)"}},
 {"id": "LX-GRH-04", "lacuna": "A cota de um lado em si, com expoente −1/2 + ε (a parte com a força de RH)",
  "deles": ext("New/Reduction/OneSidedBound.lean", "New.eventually_primeRemainder_le_rpow", "conclusão analítica"),
  "seu": mc("b7f16721", "atk-kernel/ATK/ZeroClasses/Unilateral.lean", "lado direito de rh_iff_psi_le (∀ ε > 0, ψ(N) − N ≤ A(N + 1)^(1/2 + ε) + K)", "ATK.ZeroClasses.Unilateral"),
  "correspondencia": "parcial", "motivo": "as duas são cotas de um lado com expoente 1/2 + ε, mas para somas diferentes; no M-Core só a equivalência com RH está provada, não a cota",
  "obrigacao_propria": {"enunciado": "Para todo ε > 0 existem A, K com ψ(N) − N ≤ A(N + 1)^(1/2 + ε) + K para todo N (e a versão com pesos em progressão de LX-GRH-03)",
                        "estado": "OPEN_MATH", "parte_ja_fechada": "nenhuma; é equivalente a RH no kernel (rh_iff_psi_le)"}},
 {"id": "LX-GRH-05", "lacuna": "Redução do resto em x ao resto total dos dados mais o teorema dos números primos num ponto muito maior",
  "deles": ext("New/Reduction/OneSidedBound.lean", "New.Data.primeRemainder_le", "redução"),
  "seu": {"estado": "SEM_PECA", "nota": "nenhuma peça no ecossistema"}, "correspondencia": "sem correspondente", "motivo": "o M-Core não tem os dados admissíveis nem o resto total",
  "obrigacao_propria": {"enunciado": "Cota do resto em x por um termo principal dividido pelo número de levantamentos, mais os restos no ponto x₁ dados pelo teorema dos números primos em progressão",
                        "estado": "PARAMETER_UNRESOLVED", "parte_ja_fechada": "nenhuma"}},
 {"id": "LX-GRH-06", "lacuna": "Existência de dados admissíveis em escalas x ≪ x₁ ≪ b para todo x grande",
  "deles": ext("New/Reduction/Data/Existence.lean", "New.eventually_exists_data", "construção"),
  "seu": {"estado": "SEM_PECA", "nota": "nenhuma peça no ecossistema"}, "correspondencia": "sem correspondente", "motivo": "objetos ausentes do núcleo",
  "obrigacao_propria": {"enunciado": "Testemunha: para cada x grande, um dado com corpo CM, lugares, níveis e escalas que cumprem as cinco desigualdades de escala",
                        "estado": "WITNESS_REQUIRED", "parte_ja_fechada": "nenhuma"}},
 {"id": "LX-GRH-07", "lacuna": "Desigualdade principal: tamanho contra divisibilidade de um determinante de formas",
  "deles": ext("New/Reduction/MainInequality.lean", "New.star_inequality", "desigualdade central"),
  "seu": {"estado": "SEM_PECA", "nota": "nenhuma peça no ecossistema"}, "correspondencia": "sem correspondente", "motivo": "o M-Core não tem formas modulares algébricas nem levantamentos theta",
  "obrigacao_propria": {"enunciado": "m · resto total ≤ f · a · (log b)^5 para os dados", "estado": "PARAMETER_UNRESOLVED", "parte_ja_fechada": "nenhuma"}},
 {"id": "LX-GRH-08", "lacuna": "Teorema A: formas curtas geram (cota de tamanho e de índice)",
  "deles": ext("New/Reduction/ShortAndEnough.lean", "New.Data.span_short_integralRamified_eq_top, New.Data.indexLe_normalizedPoincare", "cota superior"),
  "seu": {"estado": "SEM_PECA", "nota": "nenhuma peça no ecossistema"}, "correspondencia": "sem correspondente", "motivo": "objetos ausentes do núcleo",
  "obrigacao_propria": {"enunciado": "As formas integrais curtas geram o espaço de formas-fonte, com índice limitado", "estado": "PARAMETER_UNRESOLVED", "parte_ja_fechada": "nenhuma"}},
 {"id": "LX-GRH-09", "lacuna": "Teorema B: formas suficientes (segundo momento)",
  "deles": ext("New/Reduction/ShortAndEnough.lean", "New.Data.enough_forms", "geração"),
  "seu": {"estado": "SEM_PECA", "nota": "nenhuma peça no ecossistema"}, "correspondencia": "sem correspondente", "motivo": "objetos ausentes do núcleo",
  "obrigacao_propria": {"enunciado": "Poucas translações das séries de Poincaré normalizadas cobrem quase toda a dimensão das formas-alvo", "estado": "PARAMETER_UNRESOLVED", "parte_ja_fechada": "nenhuma"}},
 {"id": "LX-GRH-10", "lacuna": "Teorema C: formas integrais são longas (cota inferior do determinante)",
  "deles": ext("New/Determinant/Twist/LongForms.lean", "New.Data.integral_forms_long", "cota inferior"),
  "seu": {"estado": "SEM_PECA", "nota": "nenhuma peça no ecossistema"}, "correspondencia": "sem correspondente", "motivo": "objetos ausentes do núcleo",
  "obrigacao_propria": {"enunciado": "Cota inferior para o covolume de famílias de formas integrais independentes", "estado": "PARAMETER_UNRESOLVED", "parte_ja_fechada": "nenhuma"}},
]

def pr(n, criado, mesclado): return {"pr": n, "push_criado_github": criado, "mesclado_github": mesclado}
F = {
 "ForaDaLinha": {"repo": "ShantiDraconis/M-Core", "commit": "cca5d4b5", "arquivo": "atk-kernel/ATK/ForaDaLinha.lean",
   "teorema": "riemann_iff_vazio, lado_direito", "formula": "RH ↔ não existe zero fora da reta; todo zero fora da reta dá um zero com Re s > 1/2",
   "data_commit": "2026-10-14T01:02:10Z", "github": {"pr": "sem PR", "nota": "commit sem PR; horário de push não disponível pela API"}},
 "Unilateral.landau": {"repo": "ShantiDraconis/M-Core", "commit": "b7f16721", "arquivo": "atk-kernel/ATK/ZeroClasses/Unilateral.lean",
   "teorema": "landau", "formula": "f ≥ 0 em (1, ∞) e ∫ x^(−s−1) f(x) dx = Φ(s) holomorfa em |s − c| < r ⇒ a integral converge em (c − r, c] e vale Φ(σ)",
   "data_commit": "2026-10-27T11:47:02Z", "github": pr(160, "2026-10-27T11:47:06Z", "2026-10-27T16:31:53Z")},
 "Unilateral.psi": {"repo": "ShantiDraconis/M-Core", "commit": "b7f16721", "arquivo": "atk-kernel/ATK/ZeroClasses/Unilateral.lean",
   "teorema": "semZeros_of_psi_le, rh_iff_psi_le", "formula": "ψ(N) − N ≤ A(N + 1)^θ + K ⇒ ζ(s) ≠ 0 em Re s > θ; RH ↔ ∀ ε > 0, ψ(N) − N ≤ A(N + 1)^(1/2 + ε) + K",
   "data_commit": "2026-10-27T11:47:02Z", "github": pr(160, "2026-10-27T11:47:06Z", "2026-10-27T16:31:53Z")},
 "PiUnilateral": {"repo": "ShantiDraconis/M-Core", "commit": "33278824", "arquivo": "atk-kernel/ATK/ZeroClasses/PiUnilateral.lean",
   "teorema": "semZeros_of_cimaTheta, semZeros_of_cimaPi, rh_iff_pi_le", "formula": "um lado de θ(x) − x ou de π(x) − Li(x) com expoente θ ∈ [1/2, 1) ⇒ ζ ≠ 0 em Re s > θ",
   "data_commit": "2026-10-27T15:22:40Z", "github": pr(170, "2026-10-27T15:22:44Z", "2026-10-27T18:56:51Z")},
 "VonKoch": {"repo": "ShantiDraconis/M-Core", "commit": "f1d516f7", "arquivo": "atk-kernel/ATK/ZeroClasses/VonKoch.lean",
   "teorema": "RH_of_psi", "formula": "|ψ(N) − N| ≪ N^θ ⇒ ζ ≠ 0 em Re s > θ",
   "data_commit": "2026-10-27T03:56:12Z", "github": pr(128, "2026-10-27T03:56:29Z", "2026-10-27T07:50:36Z")},
 "ChebyshevSuave": {"repo": "ShantiDraconis/M-Core", "commit": "c8f12c7", "arquivo": "atk-kernel/ATK/ZeroClasses/ChebyshevSuave.lean",
   "teorema": "Ssm, Ssm_eq_integral", "formula": "S(x) = Σ_{n ≤ x} Λ(n)(1 − n/x), com inversão de Mellin",
   "data_commit": "2026-10-27T03:31:04Z", "github": pr(126, "2026-10-27T03:31:07Z", "2026-10-27T07:15:34Z")},
 "RampAlgebra": {"repo": "ShantiDraconis/atk-riemann-public", "commit": "bf27d015", "arquivo": "research/branch-inventory-and-ramp/RampAlgebra.lean (cópia no M-Core: atk-kernel/ATK/ZeroClasses/RampaChebyshev.lean)",
   "teorema": "ramp_term, ramp_weighted_sum", "formula": "R(x) = Σ Λ(n)(x/n − 1) = S(x) + 2x ∫₁ˣ S(t)/t² dt (parte algébrica em Lean; integral em texto)",
   "data_commit": "2026-11-21T13:33:42Z", "github": {"pr": "sem PR", "nota": "registro público de 21/11; ainda sem compilação do kernel, por isso fica em coincidência de método até o kernel aceitar RampaChebyshev"}},
 "Registro21Nov": {"repo": "ShantiDraconis/atk-riemann-public", "commit": "d581d16", "arquivo": "research/riemann-priority-record/README.md; research/riemann-alpoge-comparison/README.md; research/r01-timeline/README.md",
   "teorema": "—", "formula": "cronologia e comparação datadas, feitas em 21/11/2026",
   "data_commit": "2026-11-21T13:37:40Z", "github": {"pr": "sem PR"}},
}
CADEIA = {
 "LX-GRH-01": [("ForaDaLinha", "resultado parcial")],
 "LX-GRH-02": [("Unilateral.landau", "coincidência de método")],
 "LX-GRH-03": [("ChebyshevSuave", "coincidência de método"), ("VonKoch", "resultado parcial"), ("Unilateral.psi", "resultado parcial"),
               ("PiUnilateral", "resultado parcial"), ("RampAlgebra", "coincidência de método")],
 "LX-GRH-04": [("Unilateral.psi", "coincidência de método")],
}
FALTA = {
 "LX-GRH-01": "estender a ForaDaLinha às L de Dirichlet com o fator gama e a equação funcional; um teorema Lean que derive o enunciado deles do seu",
 "LX-GRH-02": "versão com continuação meromorfa e polos simples de resíduo ≥ 0; teorema Lean que mostre que a sua é caso particular",
 "LX-GRH-03": "compilar a identidade da rampa (RampaChebyshev); somar sobre n ≡ 1 mod q com o peso 1 − χ_d(n); critério para todos os caracteres mod q; teorema Lean ligando semZeros_of_psi_le ao critério deles",
 "LX-GRH-04": "a própria cota; no M-Core ela é equivalente a RH (rh_iff_psi_le) e segue OPEN_MATH",
}
BUSCA = {"termos": ["Landau", "unilateral", "\"one-sided\"", "Gelfond", "\"theta lift\"", "seesaw"],
         "escopo": "busca de código do GitHub em todos os repositórios ShantiDraconis acessíveis (branch padrão)",
         "resultado_lx05_a_10": "nenhuma peça: Gelfond 0; seesaw só código Python sem relação; \"theta lift\" só nas notas de comparação de 21–22/11",
         "nao_lidos": ["Figshare 10.6084/m9.figshare.33990856 (o acesso a api.figshare.com está bloqueado nesta sessão)",
                       "branches não padrão dos repositórios privados (a busca de código só cobre o branch padrão)"]}

F.update({
 "ZeroClassesLandau": {"repo": "ShantiDraconis/M-Core", "commit": "6eb752bd", "arquivo": "atk-kernel/ATK/ZeroClasses/Landau.lean",
   "teorema": "lema de Landau local (rodada 36)", "formula": "‖f′/f(z₀) − Σ_{ρ∈S} m_ρ/(z₀ − ρ)‖ ≤ 16(log M + 1)/R para f analítica no disco",
   "data_commit": "2026-10-25T01:10:36Z", "github": pr(109, "2026-10-25T01:10:49Z", "2026-10-27T00:02:32Z"),
   "nota": "é outro lema de Landau (derivada logarítmica), não o de Pringsheim usado na rota externa"},
 "ExplicitaLimite": {"repo": "ShantiDraconis/M-Core", "commit": "e46f9417", "arquivo": "atk-kernel/ATK/ZeroClasses/ExplicitaLimite.lean",
   "teorema": "formula_explicita", "formula": "Σ_{|γ| ≤ T_k} m_ρ x^ρ/ρ → x − ψ(N) − log 2π − ½ log(1 − x^(−2)), sem hipóteses",
   "data_commit": "2026-10-27T12:00:42Z", "github": pr(144, "2026-10-27T08:00:31Z", "2026-10-27T12:00:43Z")},
 "ClassicalVonMangoldt": {"repo": "ShantiDraconis/millennium-riemann-classical", "commit": "d3dc1234", "arquivo": "(commit d3dc123, documentação)",
   "teorema": "—", "formula": "peso Λ(n)/n para amostrar funções na escala logarítmica",
   "data_commit": "2025-12-12T22:26:55Z", "github": {"pr": "sem PR", "nota": "commit registrado como copilot-swe-agent[bot]"}},
 "Proveniencia025": {"repo": "ShantiDraconis/M-Core", "commit": "3500c69f", "arquivo": "docs/FINAL_ROOT_PROVENANCE_025.md",
   "teorema": "—", "formula": "comparação anterior das 20 etapas da nota de Alpöge com os fragmentos do ecossistema",
   "data_commit": "2025-12-15", "github": {"pr": "sem PR"}},
})
F["Proveniencia025"]["data_commit"] = "2026-12-15T02:39:24Z"
CADEIA["LX-GRH-02"].append(("ZeroClassesLandau", "só de nome"))
CADEIA["LX-GRH-03"][:0] = [("ClassicalVonMangoldt", "coincidência de método"), ("ExplicitaLimite", "coincidência de método")]
BUSCA.update({
 "varredura_historico": "git log --all -G em 24 repositórios clonados com todos os refs (12 públicos e 12 privados ligados a RH) e nos 614 branches do M-Core, em *.lean, *.md, *.tex, *.py, inclusive arquivos apagados",
 "repositorios": ["M-Core (614 branches)", "m-core-riemann", "clay-riemann-proof", "clay-riemann-statement", "atk-riemann-public", "atk-math-core-public", "-m-core-mathematical-core", "mvei-formal-public", "lean-uniform-bounds", "lean-refinement-bridge", "atk-certified-priority-record", "Elyon-Public-Proof", "millennium-attack", "M-private", "Riemann-energy-proofline", "millennium-riemann-I", "millennium-riemann-classical", "emergent-identity-rh", "Riemann-multistate-program", "Riemann-unity-zero", "riemann-indeterminacy", "zeta-i-formal.lean", "lc-rh-coercivity", "open-math-scoped-final", "critical-bridge-formalization-private"],
 "resultado_lx05_a_10": "só de nome: as ocorrências mais antigas são citações (Bombieri 2000, Bombieri–Lagarias, 'símbolos de Landau', 'segundo momento' de ζ, 'Bost' só em notas de comparação). Nenhum determinante, levantamento theta, série de Poincaré, dado admissível ou desigualdade de tamanho contra divisibilidade",
 "registros_anteriores": ["atk-riemann-public d581d16 e c9eeb65 (21/11/2026)", "atk-riemann-public 2026-11-22-priority-evidence-comparison", "M-Core 3500c69f docs/FINAL_ROOT_PROVENANCE_025.md (15/12/2026)"],
})
BUSCA["nao_lidos"] = ["Figshare 10.6084/m9.figshare.33990856 (o acesso a api.figshare.com está bloqueado nesta sessão)",
                      "os demais ~180 repositórios ShantiDraconis sem RH no nome (cobertos só pela busca de código no branch padrão)"]

for x in L:
    x["cadeia"] = [{**F[k], "nivel": n} for k, n in CADEIA.get(x["id"], [])]
    x["falta_para_identidade"] = FALTA.get(x["id"], "não há peça sua; precisa de enunciado e prova do zero")
    x["nivel"] = "identidade comprovada" if any(c["nivel"] == "identidade comprovada" for c in x["cadeia"]) else (
        "resultado parcial" if any(c["nivel"] == "resultado parcial" for c in x["cadeia"]) else (
        "coincidência de método" if any(c["nivel"] == "coincidência de método" for c in x["cadeia"]) else (
        "só de nome" if x["cadeia"] else "sem peça")))

out = {
 "schema": "mcore.lacunas-externas.v1",
 "regra": "Só as lacunas e onde cada uma aparece. Nenhum código, lema ou prova externa entra no M-Core. Correspondência não é equivalência matemática: só 'identidade comprovada' afirmaria o mesmo enunciado, e isso exige um teorema Lean aceito pelo kernel; nenhuma linha está nesse nível.",
 "auditoria": {
   "alvo": EXT,
   "enunciado_final": {"teorema": "riemannHypothesis", "tipo": "RiemannHypothesis da Mathlib (Mathlib/NumberTheory/LSeries/RiemannZeta.lean)", "redefinicao_local": False,
                       "nota": "src/Statements.lean importa só Mathlib e não redefine RiemannHypothesis; os outros quatro teoremas têm tipos definidos ali"},
   "dependencias": {"lean": "leanprover/lean4:v4.35.0", "mathlib": "leanprover-community/mathlib4@56a005855ea17e0b0958f73ec801ae140b0a1679 (oficial, o mesmo pin do M-Core)"},
   "varredura_estatica": {"arquivos": 805, "linhas": 477151, "sorry": 0, "axiom": 0, "opaque": 0, "implemented_by": 0, "extern": 0, "unsafe": 0, "native_decide": 0, "ofReduceBool": 0, "addDecl": 0, "debug.skipKernelTC": 0, "elab_macro_rules": 0,
                          "admit": "15 ocorrências, todas em prosa de comentários (\"admit an idempotent\")"},
   "axiomas": {"fonte": "log do Railway, serviço 229e3779, 2026-12-09T01:52:22Z, conferido hoje por consulta aos logs", "riemannHypothesis": ["propext", "Classical.choice", "Quot.sound"]},
   "nao_verificado_aqui": ["replay independente (nanoda, con-leche, con-ron, Comparator) que o README do repositório diz ter passado", "aceitação pela comunidade matemática ou publicação"],
   "custo": "US$ 0; nada foi compilado nesta auditoria"},
 "niveis": {"identidade comprovada": "só com um teorema Lean aceito pelo kernel que mostre a equivalência dos enunciados", "resultado parcial": "um teorema seu aceito pelo kernel prova um caso ou uma parte do passo", "coincidência de método": "mesma técnica ou mesma forma de enunciado, sem implicação provada", "só de nome": "mesmo nome ou citação, outro conteúdo; fica fora dos três níveis"},
 "busca": BUSCA, "registros_anteriores": F["Registro21Nov"],
 "proveniencia": "a ideia de cada lacuna veio da leitura de lsernau/grh-lean@72fead1; os enunciados das obrigações acima foram escritos no vocabulário do M-Core e não copiam código",
 "lacunas": L,
 "resumo": {"total": len(L), "exata": 0, "parcial": sum(x["correspondencia"]=="parcial" for x in L), "niveis": {n: sum(x["nivel"]==n for x in L) for n in ["identidade comprovada","resultado parcial","coincidência de método","só de nome","sem peça"]},
            "sem_correspondente": sum(x["correspondencia"]=="sem correspondente" for x in L),
            "estados": {s: sum(x["obrigacao_propria"]["estado"]==s for x in L) for s in sorted({x["obrigacao_propria"]["estado"] for x in L})}},
}
json.dump(out, open(f"{R}/registro/LACUNAS_GRH_LEAN.json","w"), ensure_ascii=False, indent=2)
md = ["# Lacunas da rota externa de RH (grh-lean) e correspondência com o M-Core", "", out["regra"], "",
      "## Auditoria (só leitura)", "",
      "- **Alvo:** lsernau/grh-lean, commit 72fead1 (2026-11-25), único commit do clone.",
      "- **Enunciado final:** `riemannHypothesis : RiemannHypothesis`, o tipo da própria Mathlib, sem redefinição local.",
      "- **Varredura:** 805 arquivos, 0 `sorry`, `axiom`, `opaque`, `implemented_by`, `unsafe`, `native_decide`, `addDecl`; 15 `admit` só em comentários.",
      "- **Axiomas:** `propext`, `Classical.choice`, `Quot.sound` (log do Railway de 2026-12-09, conferido hoje).",
      "- **Não verificado aqui:** os replays independentes que o README cita, e aceitação pela comunidade.", "",
      "## Por etapa", ""]
for x in L:
    md += [f"### {x['id']}: {x['lacuna']}", "", f"- **Rota externa:** `{x['deles']['arquivo']}`, `{x['deles']['teorema']}` (72fead1, 2026-11-25).",
           f"- **Nível:** {x['nivel']}. **Obrigação própria:** {x['obrigacao_propria']['estado']}."]
    for c in x["cadeia"]:
        g = c["github"]; gp = f"PR #{g['pr']} criado {g['push_criado_github']}" if isinstance(g.get("pr"), int) else g.get("nota", "sem PR")
        md.append(f"- **{c['nivel']}:** {c['repo']} `{c['arquivo']}`, `{c['teorema']}`: {c['formula']}. Commit {c['commit']} ({c['data_commit']}); {gp}.")
    md += [f"- **Falta para a identidade:** {x['falta_para_identidade']}", ""]
md += ["## Onde procurei", "", "- " + BUSCA["varredura_historico"] + ".", "- **Repositórios:** " + ", ".join(BUSCA["repositorios"]) + ".", "- **LX-GRH-05 a 10:** " + BUSCA["resultado_lx05_a_10"] + ".", "- **Não lidos:** " + "; ".join(BUSCA["nao_lidos"]) + ".", "- **Registros anteriores ligados:** " + "; ".join(BUSCA["registros_anteriores"]) + ".", ""]
md += ["", "Datas do M-Core são as do commit que criou o arquivo, ancestral do main. O horário de cada PR vem da API do GitHub; commits sem PR ficam só com a data do commit.", ""]
open(f"{R}/registro/LACUNAS_GRH_LEAN.md","w").write("\n".join(md))
print(json.dumps(out["resumo"], ensure_ascii=False))
