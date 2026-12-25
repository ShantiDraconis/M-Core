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
  "seu": None, "correspondencia": "sem correspondente", "motivo": "o M-Core não tem os dados admissíveis nem o resto total",
  "obrigacao_propria": {"enunciado": "Cota do resto em x por um termo principal dividido pelo número de levantamentos, mais os restos no ponto x₁ dados pelo teorema dos números primos em progressão",
                        "estado": "PARAMETER_UNRESOLVED", "parte_ja_fechada": "nenhuma"}},
 {"id": "LX-GRH-06", "lacuna": "Existência de dados admissíveis em escalas x ≪ x₁ ≪ b para todo x grande",
  "deles": ext("New/Reduction/Data/Existence.lean", "New.eventually_exists_data", "construção"),
  "seu": None, "correspondencia": "sem correspondente", "motivo": "objetos ausentes do núcleo",
  "obrigacao_propria": {"enunciado": "Testemunha: para cada x grande, um dado com corpo CM, lugares, níveis e escalas que cumprem as cinco desigualdades de escala",
                        "estado": "WITNESS_REQUIRED", "parte_ja_fechada": "nenhuma"}},
 {"id": "LX-GRH-07", "lacuna": "Desigualdade principal: tamanho contra divisibilidade de um determinante de formas",
  "deles": ext("New/Reduction/MainInequality.lean", "New.star_inequality", "desigualdade central"),
  "seu": None, "correspondencia": "sem correspondente", "motivo": "o M-Core não tem formas modulares algébricas nem levantamentos theta",
  "obrigacao_propria": {"enunciado": "m · resto total ≤ f · a · (log b)^5 para os dados", "estado": "PARAMETER_UNRESOLVED", "parte_ja_fechada": "nenhuma"}},
 {"id": "LX-GRH-08", "lacuna": "Teorema A: formas curtas geram (cota de tamanho e de índice)",
  "deles": ext("New/Reduction/ShortAndEnough.lean", "New.Data.span_short_integralRamified_eq_top, New.Data.indexLe_normalizedPoincare", "cota superior"),
  "seu": None, "correspondencia": "sem correspondente", "motivo": "objetos ausentes do núcleo",
  "obrigacao_propria": {"enunciado": "As formas integrais curtas geram o espaço de formas-fonte, com índice limitado", "estado": "PARAMETER_UNRESOLVED", "parte_ja_fechada": "nenhuma"}},
 {"id": "LX-GRH-09", "lacuna": "Teorema B: formas suficientes (segundo momento)",
  "deles": ext("New/Reduction/ShortAndEnough.lean", "New.Data.enough_forms", "geração"),
  "seu": None, "correspondencia": "sem correspondente", "motivo": "objetos ausentes do núcleo",
  "obrigacao_propria": {"enunciado": "Poucas translações das séries de Poincaré normalizadas cobrem quase toda a dimensão das formas-alvo", "estado": "PARAMETER_UNRESOLVED", "parte_ja_fechada": "nenhuma"}},
 {"id": "LX-GRH-10", "lacuna": "Teorema C: formas integrais são longas (cota inferior do determinante)",
  "deles": ext("New/Determinant/Twist/LongForms.lean", "New.Data.integral_forms_long", "cota inferior"),
  "seu": None, "correspondencia": "sem correspondente", "motivo": "objetos ausentes do núcleo",
  "obrigacao_propria": {"enunciado": "Cota inferior para o covolume de famílias de formas integrais independentes", "estado": "PARAMETER_UNRESOLVED", "parte_ja_fechada": "nenhuma"}},
]
out = {
 "schema": "mcore.lacunas-externas.v1",
 "regra": "Só as lacunas e onde cada uma aparece. Nenhum código, lema ou prova externa entra no M-Core. Correspondência não é equivalência matemática: só 'exata' afirmaria o mesmo enunciado, e nenhuma linha foi marcada assim.",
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
 "proveniencia": "a ideia de cada lacuna veio da leitura de lsernau/grh-lean@72fead1; os enunciados das obrigações acima foram escritos no vocabulário do M-Core e não copiam código",
 "lacunas": L,
 "resumo": {"total": len(L), "exata": 0, "parcial": sum(x["correspondencia"]=="parcial" for x in L), "so_de_nome": 0,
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
      "## Tabela", "", "| Lacuna | Onde está na rota externa (72fead1, 2026-11-25) | Onde está no M-Core | Data no M-Core | Kernel | Correspondência | Obrigação própria |", "|---|---|---|---|---|---|---|"]
for x in L:
    s = x["seu"]
    md.append(f"| {x['id']}: {x['lacuna']} | `{x['deles']['arquivo']}`: `{x['deles']['teorema']}` | " +
              (f"`{s['arquivo']}`: {s['teoremas']} | {s['data_commit'][:10]} ({s['commit_criacao']}) | {s['estado_kernel']} | " if s else "nenhum | — | — | ") +
              f"{x['correspondencia']} | {x['obrigacao_propria']['estado']} |")
md += ["", "Datas do M-Core são as do commit que criou o arquivo, ancestral do main. A data de push no GitHub não foi conferida.", ""]
open(f"{R}/registro/LACUNAS_GRH_LEAN.md","w").write("\n".join(md))
print(json.dumps(out["resumo"], ensure_ascii=False))
