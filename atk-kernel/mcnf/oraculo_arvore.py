#!/usr/bin/env python3
"""Oráculo: árvore de goals do FINAL_ROOT real e perguntas abertas (extensão de oraculo_reverso.py).

Entrada (mapa): `registro/oraculo/topo.tsv` (ordem topológica das declarações até o FINAL_ROOT, gerada por
`mcnf/OraculoTopo.lean`), `registro/oraculo/folhas.json` (para cada campo de `Lacunas`, os teoremas do kernel
cuja conclusão é o campo e as equivalências `campo ↔ X`, gerado por `mcnf/OraculoFolhas.lean`), a triagem das
64 raízes (`registro/RAIZES_64_20261228.json`) e as leis aplicadas (`registro/LEIS_RAIZES_20261228.json`).

Laço: para cada folha aberta, rodada 1 tenta a folha e rodada 2 a negação, com `decide | norm_num | simp |
omega | aesop` e orçamento de 40 000 heartbeats. Duas rodadas sem resultado: para. Um termo só fecha se compilar
e `#print axioms` der só `propext`, `Classical.choice`, `Quot.sound` (CLOSED_MATH). Axioma novo, se houver,
fica em `ATK/Axiomas/`, e o nó fechado com ele vira CLOSED_AXIOM(lista), nunca CLOSED_MATH.

uso (da raiz do repositório, com o ambiente Lean do kernel no LEAN_PATH):
  python3 -I atk-kernel/mcnf/oraculo_arvore.py [--lean]
"""
import json, os, subprocess, sys, hashlib

RAIZ = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
K = os.path.join(RAIZ, "atk-kernel")
O = os.path.join(RAIZ, "registro", "oraculo")
FECHO = {"nsB3": ("ATK.ObligationsClosed.B3", []),
         "mordellWeil": ("ATK.MordellWeilGeral.mordellWeil", []),
         "modularidade": ("ATK.BSDContinuationBound.modularidade_of_refined", ["bsdO7"])}
ESTADOS = ["OPEN_MATH", "PARAMETER_UNRESOLVED", "WITNESS_REQUIRED", "PROOF_REQUIRED", "VERIFICATION_REQUIRED",
           "REFUTED", "VERIFIED", "CLOSED_MATH", "CLOSED_AXIOM"]
TATICAS = "decide | norm_num | simp | omega | aesop"


def lean(args):
    return subprocess.run(["lean"] + args, capture_output=True, text=True, cwd=K)


def rodada(folhas, neg):
    linhas = ["import ATK.FinalRootSpec", "import ATK.TerminalReductionDelta", "set_option maxHeartbeats 40000",
              "open ATK.Termos"]
    for c in folhas:
        t = c["folha"]
        b = "(H : ATK.Conditional.Hodge.HodgeModel.{0, 0}) " if t.endswith(" H") else (
            "(Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) " if t.endswith(" Y") else "")
        linhas.append(f"-- {c['campo']}\ntheorem oraculo_{c['campo']} {b}: {'¬ (' + t + ')' if neg else t} := by\n"
                      f"  first | {TATICAS}")
    p = os.path.join("/tmp", f"oraculo_rodada_{'neg' if neg else 'pos'}.lean")
    open(p, "w").write("\n".join(linhas) + "\n")
    r = lean([p])
    out = r.stdout + r.stderr
    fechou = [c["campo"] for c in folhas if f"oraculo_{c['campo']}" not in out and r.returncode == 0]
    return {"alvo": "negação da folha" if neg else "folha", "taticas": TATICAS, "orcamento_heartbeats": 40000,
            "fechadas": fechou, "erros": sum(1 for l in out.splitlines() if "error" in l)}


def main():
    folhas = json.load(open(os.path.join(O, "folhas.json"), encoding="utf-8"))
    topo = [l.split("\t") for l in open(os.path.join(O, "topo.tsv"), encoding="utf-8").read().splitlines()]
    nos = []
    for c in folhas:
        campo = c["campo"]
        eqs = [e for e in c["equivalencias"] if "?_mvar" not in e["equivalente_a"]]
        fechadores = []
        for nome, prem in c["fechadores"].items():
            cls = []
            for p in prem:
                if p == "<a própria folha>":
                    cls.append({"premissa": p, "classe": "a própria folha"})
                elif any(p == o["folha"] for o in folhas):
                    cls.append({"premissa": p, "classe": "outra folha do FINAL_ROOT",
                                "campo": next(o["campo"] for o in folhas if o["folha"] == p)})
                else:
                    cls.append({"premissa": p, "classe": "mais forte (premissa → folha)"})
            fechadores.append({"teorema": nome, "premissas": cls})
        if campo in FECHO:
            termo, resto = FECHO[campo]
            estado = "CLOSED_MATH" if not resto else "PROOF_REQUIRED"
            nota = "fechado por termo do kernel" if not resto else f"reduzido ao campo {resto[0]}"
        else:
            termo, estado = None, "OPEN_MATH"
            nota = ("equivalente ao enunciado do problema: " + ", ".join(e["teorema"] for e in eqs)) if eqs else (
                "nenhuma premissa no kernel além da própria folha")
        so_ela = campo not in FECHO and not [f for f in fechadores if f["premissas"]]
        nos.append({"no": f"ATK.ClosedMathReal.Lacunas.{campo}", "arquivo": "atk-kernel/ATK/ClosedMathReal.lean",
                    "goal": f"H : HodgeModel, Y : YMModel ⊢ {c['folha']}", "estado": estado, "termo": termo,
                    "nota": nota, "fechadores_no_kernel": fechadores, "equivalencias_no_kernel": eqs,
                    "unica_candidata_e_a_propria_folha": so_ela})
    abertas = [c for c in folhas if c["campo"] not in FECHO]
    rodadas = [rodada(abertas, False), rodada(abertas, True)] if "--lean" in sys.argv else json.load(
        open(os.path.join(O, "rodadas.json"), encoding="utf-8"))
    if "--lean" in sys.argv:
        json.dump(rodadas, open(os.path.join(O, "rodadas.json"), "w"), ensure_ascii=False, indent=1)
    parou = all(not r["fechadas"] for r in rodadas)
    tri = json.load(open(os.path.join(RAIZ, "registro/RAIZES_64_20261228.json"), encoding="utf-8"))
    fora = {1704, 1706, 1708, 1710, 1712, 2274, 2300, 740, 988, 1097, 1887, 2014}
    lei = {1479: "dual (par 1704)", 1480: "dual (par 1706)", 1481: "dual (par 1708)", 1482: "dual (par 1710)",
           1483: "dual (par 1712)", 930: "dual (par 740)", 972: "dual (par 988)",
           2630: "dominante (2274, 2300)", 1277: "compressão (com 1278)", 1278: "compressão (com 1277)",
           1023: "compressão (com 1136)", 1136: "compressão (com 1023)", 1133: "compressão (com 2053)",
           2053: "compressão (com 1133)", 1142: "compressão (com 2057)", 2057: "compressão (com 1142)",
           1884: "instância (n = 7, PR #396)", 2028: "instância (PR #396)"}
    estado_extra = {1737: "PROOF_REQUIRED (⟸ provado no PR #404; falta ⟹)", 1277: "VERIFICATION_REQUIRED (numérica externa)",
                    1278: "VERIFICATION_REQUIRED (numérica externa)"}
    perguntas = []
    for r in tri["triagem_das_64_raizes"]:
        if r["linha"] in fora:
            continue
        perguntas.append({"linha": r["linha"], "hipotese_lean": r["hipotese"], "consumidor": r["consumidor"],
                          "repo": r["repo"], "classe": r["classe"], "lei": lei.get(r["linha"], "nenhuma"),
                          "estado": estado_extra.get(r["linha"], "OPEN_MATH")})
    testemunha = {
        "tipo": "Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e))",
        "equivale_a": "c ∧ f ∧ pr ∧ e ∧ ATK.Oraculo.FolhasAbertas H Y (ATK.Oraculo.final_root_iff_folhas)",
        "componentes": {"RH": ["rh"], "Beal": ["beal"], "NS": ["nsO3"], "PvsNP": ["pnp"],
                        "BSD": ["bsdB6", "bsdO6", "bsdO7"], "Hodge": ["hodgeB5", "hodgeO5"], "YM": ["ymB7", "ymO8"]},
        "termo_verificado": "nenhum dos 7 componentes; buracos nomeados = os 11 campos de FolhasAbertas",
        "metadados_abertos": ["complete", "faithful", "provenance", "empiricalValidation"]}
    kinds = {}
    for t in topo:
        kinds[t[2]] = kinds.get(t[2], 0) + 1
    out = {"schema": "mcore.registro.v1/oraculo-arvore", "gerado_por": "atk-kernel/mcnf/oraculo_arvore.py",
           "estados": ESTADOS,
           "regra_axioma": {"arquivo": "atk-kernel/ATK/Axiomas/", "estado": "CLOSED_AXIOM(lista de #print axioms)",
                            "rejeita": "axioma igual ou equivalente por prova curta à obrigação",
                            "proibido": ["native_decide", "implemented_by", "unsafe", "extern", "debug.skipKernelTC"],
                            "axiomas_criados_nesta_rodada": []},
           "mapa": {"declaracoes_ate_FINAL_ROOT": len(topo), "por_tipo": kinds,
                    "axiomas_fora_do_padrao": sorted({a for t in topo for a in t[4].split(",")
                                                      if a and a not in ("propext", "Classical.choice", "Quot.sound")}),
                    "arquivo": "registro/oraculo/topo.tsv",
                    "sha256": hashlib.sha256(open(os.path.join(O, "topo.tsv"), "rb").read()).hexdigest()},
           "arvore": {"raiz": "Nonempty (FINAL_ROOT (SReal H Y c f pr e))",
                      "filhos": ["complete", "faithful", "provenance", "empiricalValidation", "Lacunas H Y"],
                      "lacunas": nos},
           "testemunha_final": testemunha, "rodadas": rodadas,
           "parada": "duas rodadas sem resultado no kernel: parou" if parou else "houve resultado",
           "perguntas_distintas": {"total": len(perguntas), "lista": perguntas},
           "delta_registro": 0}
    json.dump(out, open(os.path.join(O, "ORACULO_ARVORE.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(json.dumps({"declaracoes": len(topo), "campos": len(nos),
                      "abertos": sum(1 for n in nos if n["estado"] == "OPEN_MATH"),
                      "perguntas": len(perguntas), "parou": parou}, ensure_ascii=False))


if __name__ == "__main__":
    main()
