#!/usr/bin/env python3
"""O "100 %" de cada problema e de que ele é feito (Shanti Draconis).

100 % = a rota condicional completa do problema no ATK: pontes e ligações (matemática padrão), a lei de composição
(o teorema condicional `<problema>_conditional`) e os produtores (núcleo rígido). Peso igual por peça; o "já temos"
usa o mesmo mapa de estados da convergência (convergencia.STATUS), então nada é digitado à mão.

Além da rota, para cada problema:
- matemática nova: arquivos do ATK que atacam o núcleo rígido (tentativas, reduções); contam 0 % até descarregarem
  um produtor no kernel;
- tendência: evidência numérica; nunca conta como prova.

Peso igual por peça NÃO mede dificuldade: o núcleo rígido é tipicamente equivalente ao próprio problema
(ex.: RH ⟺ D_N → 0 está provado no kernel, ATK.NecessidadeRH.rh_iff_DN). A resolução terminal é outra coluna.

Uso (da raiz do repositório): python3 atk-kernel/mcnf/resolucao.py [saida.json]
"""
import glob
import json
import os
import re
import subprocess
import sys

AQUI = os.path.dirname(os.path.abspath(__file__))
KERNEL = os.path.dirname(AQUI)
RAIZ = os.path.dirname(KERNEL)
sys.path.insert(0, AQUI)
from convergencia import STATUS  # noqa: E402

# Crédito no kernel: só o que o kernel aceitou. Literatura (publicado e não formalizado) fica em coluna própria.
KERNEL_CREDITO = {"PROVADA_NO_KERNEL": 100, "CLOSED": 100, "PARCIAL_NO_MODELO_DO_LANE": 50, "PARTE_DO_POSTO_NO_KERNEL": 50}
COMPOSICAO = {"Riemann": "riemann_conditional", "Beal": "beal_conditional", "Navier–Stokes": "ns_conditional",
              "P vs NP": "pvsnp_conditional", "Hodge": "hodge_conditional", "BSD": "bsd_conditional",
              "Yang–Mills": "ym_conditional"}
META = re.compile(r"(MCNFFalta|StatusFinal|EnunciadosOficiais|Ligacao\w*|Status\w*|Indice\w*)\.lean$")
PROBLEMAS = {
    "Riemann": {"cond": "ATK.Conditional.Riemann", "nucleo": r"UniformLogBound|\bDN\b|bdDistSq|Toeplitz|XiTP|Jensen",
                "numerico": ["atk-kernel/numerics/dn_N1500_prec45.csv", "atk-kernel/numerics/run_dn.py",
                             "atk-kernel/numerics/nb_gram.py", "atk-kernel/numerics/verify_vasyunin.py"]},
    "Beal": {"cond": "ATK.BealFermatDescent", "nucleo": r"ExclusaoResidual|DarmonMerel|GCDLowerBound",
             "numerico": ["atk-kernel/numerics/irregulares_p10000.csv", "atk-kernel/numerics/hmenos_p300.csv",
                          "atk-kernel/numerics/classes_ciclotomicas.py"]},
    "Navier–Stokes": {"cond": "ATK.Conditional.NavierStokes", "nucleo": r"EnstrophyAPrioriBound|EnstrofiaGlobal", "numerico": []},
    "P vs NP": {"cond": "ATK.Conditional.PvsNP", "nucleo": r"SATNotInP|NPnaoEmPpoly|ExistsPerfectFlip", "numerico": []},
    "Hodge": {"cond": "ATK.Conditional.Hodge", "nucleo": r"MiddleCodimension", "numerico": []},
    "BSD": {"cond": "ATK.Conditional.BSD", "nucleo": r"RankOpen|RefinedOpen|BSDFull",
            "numerico": ["conditional/o7_numerico/saida.json", "conditional/o7_numerico/o7.py"]},
    "Yang–Mills": {"cond": "ATK.Conditional.YangMills", "nucleo": r"ConstructiveYM4D|YMNucleo", "numerico": []},
}
# Transferências demonstradas: enunciado ⟺ resíduo (nas duas polaridades). "kernel" = teorema já certificado;
# "auditoria_direta" = submetido ao serviço de auditoria direta (Dockerfile.direct-audit), aguardando log.
TRANSFERENCIAS = {
    "Riemann": [{"teorema": "ATK.NecessidadeRH.rh_iff_DN", "forma": "RH ⟺ D_N → 0", "dado": "nada", "residuo": ["O1m"],
                 "residuo_exato": True, "estado": "kernel"}],
    "Beal": [{"teorema": "ATK.ResiduosExatos.beal_residuo", "forma": "Beal ⟺ GCDLowerBoundSmallExponents",
              "dado": "Fermat (B2)", "residuo": ["GCDLowerBoundSmallExponents"], "residuo_exato": True, "estado": "kernel", "certificado": "mcore-lean-audit e64813bb, 21/12 19:34 UTC"}],
    "Navier–Stokes": [{"teorema": "ATK.Conditional.NavierStokes.ns_conditional", "forma": "B3 ∧ O3 ⇒ NS (só suficiência)",
                       "dado": "B3", "residuo": ["O3"], "residuo_exato": False, "estado": "kernel"}],
    "P vs NP": [{"teorema": "ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P", "forma": "P ≠ NP ⟺ SAT ∉ P",
                 "dado": "Cook–Levin (B4, no kernel)", "residuo": ["O4"], "residuo_exato": True, "estado": "kernel"}],
    "Hodge": [{"teorema": "ATK.ResiduosExatos.hodge_residuo", "forma": "Hodge ⟺ MiddleCodimension",
               "dado": "KnownCases (B5)", "residuo": ["O5"], "residuo_exato": True, "estado": "kernel", "certificado": "mcore-lean-audit e64813bb, 21/12 19:34 UTC"}],
    "BSD": [{"teorema": "ATK.ResiduosExatos.bsd_residuo", "forma": "BSD ⟺ RankOpen ∧ RefinedOpen",
             "dado": "GZK (B6)", "residuo": ["O6", "O7"], "residuo_exato": True, "estado": "kernel", "certificado": "mcore-lean-audit e64813bb, 21/12 19:34 UTC"}],
    "Yang–Mills": [{"teorema": "ATK.Conditional.YangMills.ym_conditional", "forma": "B7 ∧ O8 ⇒ YM (só suficiência)",
                    "dado": "B7", "residuo": ["O8"], "residuo_exato": False, "estado": "kernel"}],
}
# Arquivos de leis/composição (comuns a todos): não contam como matemática nova de um problema.
LEIS = re.compile(r"(Termos|TeoremaGlobal|ObrigacoesMinimas|FinalRoot\w*|ClosedMath\w*|ProducerPropagation|"
                  r"VerifiedRootComposition|ClosureLinks|UnifiedPolarity|ResidualResolution|DependencyClosure|"
                  r"ObligationsClosed|Conditional(/\w+)?)\.lean$")


def lean(caminho):
    return os.path.join(KERNEL, caminho)


def onde_definido(nome):
    """Arquivo do ATK que define a última parte do nome (def/theorem/structure/abbrev/inductive)."""
    alvo = next((t for t in nome.split() if t.startswith("ATK.")), nome.split()[0])
    curto = alvo.split(".")[-1]
    r = subprocess.run(["git", "-C", KERNEL, "grep", "-l", "-E",
                        rf"^\s*(noncomputable\s+)?(def|theorem|lemma|structure|abbrev|inductive|class)\s+{re.escape(curto)}\b",
                        "--", "ATK/*.lean", "ATK/**/*.lean"], capture_output=True, text=True)
    return sorted(set(r.stdout.split()))[:3]


def main(saida):
    obrig = json.load(open(os.path.join(KERNEL, "scripts", "obligations.json")))["obligations"]
    todos_lean = subprocess.run(["git", "-C", KERNEL, "ls-files", "ATK"], capture_output=True, text=True).stdout.split()
    texto = {}
    for f in todos_lean:
        if f.endswith(".lean"):
            try:
                texto[f] = open(lean(f), encoding="utf-8", errors="replace").read()
            except OSError:
                pass
    nomes_prob = {"Navier–Stokes": "Navier–Stokes", "Yang–Mills": "Yang–Mills"}
    resultado, resumo = {}, []
    for prob, cfg in PROBLEMAS.items():
        pecas = [o for o in obrig if o["problem"].replace("-", "–") == nomes_prob.get(prob, prob)
                 or o["problem"] == prob]
        linhas = []
        for o in pecas:
            cat = "núcleo rígido" if o["kind"] in ("ABERTA", "PRODUTOR") else "matemática padrão"
            pro, contra = STATUS.get(o["status"], (0, 0))
            kern = KERNEL_CREDITO.get(o["status"], 0)
            arquivos = sorted(set(re.findall(r"ATK/[\w/]+\.lean", (o.get("proof") or "") + " " + (o.get("progress") or ""))))
            arquivos = arquivos or onde_definido(o.get("proof_theorem") or o["lean"])
            linhas.append({"peca": o["id"], "categoria": cat, "tipo": o["kind"], "estado": o["status"], "lean": o["lean"],
                           "temos_pct_da_peca": kern, "literatura_pct_da_peca": pro, "contra_pct_da_peca": contra, "arquivos": arquivos,
                           "referencia": o.get("ref", "")})
        # Lei de composição do problema: o teorema condicional (pontes ∧ produtores ⇒ enunciado).
        cond_arqs = onde_definido(COMPOSICAO[prob])
        linhas.append({"peca": "composição", "categoria": "leis", "tipo": "LEI", "estado": "PROVADA_NO_KERNEL",
                       "lean": COMPOSICAO[prob], "temos_pct_da_peca": 100, "literatura_pct_da_peca": 100, "contra_pct_da_peca": 0,
                       "arquivos": cond_arqs, "referencia": "lógica: (pontes ∧ produtores) ⇒ enunciado"})
        peso = 100 / len(linhas)
        por_cat = {}
        for l in linhas:
            c = por_cat.setdefault(l["categoria"], {"do_100": 0.0, "temos": 0.0, "literatura": 0.0, "pecas": []})
            c["do_100"] += peso
            c["temos"] += peso * l["temos_pct_da_peca"] / 100
            c["literatura"] += peso * l["literatura_pct_da_peca"] / 100
            c["pecas"].append(l["peca"])
        nucleo_re = re.compile(cfg["nucleo"])
        das_pecas = {a for l in linhas for a in l["arquivos"]}
        nova = sorted(f for f, t in texto.items() if nucleo_re.search(t) and not LEIS.search(f)
                      and not META.search(f) and f not in das_pecas)
        numerico = [f for f in cfg["numerico"] if os.path.exists(os.path.join(RAIZ, f))]
        temos = round(sum(c["temos"] for c in por_cat.values()))
        com_lit = round(sum(c["literatura"] for c in por_cat.values()))
        resultado[prob] = {
            "resolucao_terminal_pct": 0,
            "indicadores_separados": {
                "cobertura_estrutural_da_rota_pct": temos,
                "pecas_aceitas_pelo_kernel": sum(1 for l in linhas if l["temos_pct_da_peca"] == 100),
                "pecas_total": len(linhas),
                "transferencias_demonstradas": TRANSFERENCIAS.get(prob, []),
                "reducao_do_residuo_demonstrada": any(t["residuo_exato"] for t in TRANSFERENCIAS.get(prob, [])),
                "testemunhas_terminais_construidas": 0,
                "leitura": "cobertura não é dificuldade resolvida; uma rota alternativa integral fecha sem preencher a rota antiga",
            },
            "rota_pct_temos_no_kernel": temos,
            "rota_pct_contando_literatura": com_lit,
            "composicao_do_100": {k: {"do_100_pct": round(v["do_100"]), "temos_no_kernel_pct": round(v["temos"]),
                                      "com_literatura_pct": round(v["literatura"]), "pecas": v["pecas"]}
                                  for k, v in por_cat.items()},
            "pecas": linhas,
            "matematica_nova": {"arquivos_que_atacam_o_nucleo": len(nova), "exemplos": nova[:12],
                                "credito": "0 % até descarregar um produtor no kernel"},
            "tendencia": {"arquivos": numerico, "credito": "evidência numérica; não é prova"},
        }
        resumo.append({"problema": prob, "kernel": temos, "com_literatura": com_lit,
                       **{k: f"{round(v['temos'])}/{round(v['do_100'])}" for k, v in por_cat.items()},
                       "nova_arquivos": len(nova), "tendencia_arquivos": len(numerico)})
    saida_obj = {"definicao": __doc__.split("\n\n")[1].strip(), "resolucao_terminal": "0/7",
                 "por_problema": resultado, "resumo": resumo, "certificate_issued": False}
    json.dump(saida_obj, open(saida, "w"), ensure_ascii=False, indent=1)
    print("SHANTI_RESOLUCAO_100 " + json.dumps(resumo, ensure_ascii=False))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(RAIZ, "registro", "RESOLUCAO_100.json"))
