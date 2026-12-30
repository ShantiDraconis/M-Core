#!/usr/bin/env python3
"""Conteúdo verificável dos metadados `provenance` e `empiricalValidation` do FINAL_ROOT auditado.

No kernel, `ATK.Oraculo.GateFidelidade.SRealAuditado` usa `complete := Completa H Y` (provado) e
`faithful := GateHodge H ∧ GateYM Y`. `provenance` e `empiricalValidation` falam de artefatos fora do
kernel (pinos, commits, hashes, cálculos numéricos); este script os verifica e falha (código 1) se
algum item não confere. Não inventa valores: cada item compara dois registros já existentes.

uso (da raiz do repositório):  python3 -I atk-kernel/mcnf/verificar_metadados_20261230.py
"""
import hashlib, json, os, sys

RAIZ = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
K = os.path.join(RAIZ, "atk-kernel")


def ler(p):
    with open(os.path.join(RAIZ, p), encoding="utf-8") as f:
        return f.read()


def sha256(p):
    with open(os.path.join(RAIZ, p), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def manifesto():
    m = json.loads(ler("atk-kernel/lake-manifest.json"))
    return {p["name"]: p.get("rev") for p in m.get("packages", [])}


def provenance():
    itens = []
    pinos = manifesto()
    grh = json.loads(ler("atk-kernel/certificates/external/GRH-20261209.json"))
    up = grh["upstream"].split("@")[1]
    itens.append({"item": "GRH: pino do lake-manifest = upstream atestado", "ok": pinos.get("GRH") == up,
                  "manifesto": pinos.get("GRH"), "atestado": up})
    itens.append({"item": "GRH: Mathlib do atestado = Mathlib do manifesto", "ok": grh["mathlib"] == pinos.get("mathlib"),
                  "manifesto": pinos.get("mathlib"), "atestado": grh["mathlib"]})
    ax = {r["theorem"]: r["axioms"] for r in grh["results"]}
    itens.append({"item": "GRH: riemannHypothesis só com axiomas padrão (atestado)",
                  "ok": sorted(ax.get("riemannHypothesis", [])) == ["Classical.choice", "Quot.sound", "propext"]})
    prov = json.loads(ler("atk-kernel/NavierStokes/PROVENANCE.json"))
    itens.append({"item": "NS(C): Mathlib do porte = Mathlib do manifesto", "ok": prov["mathlib_pino"] == pinos.get("mathlib")})
    kd = json.loads(ler("registro/KERNEL_DELTA.json"))
    h = kd["modulos"]["ATK.NSFechamentoC"]["historico"][0]
    itens.append({"item": "NS(C): commit de origem no KERNEL_DELTA = PROVENANCE.json",
                  "ok": h["origem"]["commit"] == prov["commit"]})
    itens.append({"item": "NS(C): sha256 de NSFechamentoC.lean = registro",
                  "ok": sha256("atk-kernel/ATK/NSFechamentoC.lean") == h["sha256"]})
    itens.append({"item": "NS(C): commit_fonte preenchido (sem nulo)", "ok": bool(h.get("commit_fonte"))})
    itens.append({"item": "NS(C): axiomas padrão e leanchecker sem falha (registro)",
                  "ok": h["todos_padrao"] and h["leanchecker"]["falhas"] == 0})
    return itens


def empirical():
    itens = []
    inst = json.loads(ler("registro/INSTANCIAS_CERTIFICADAS_20261230.json"))
    estatutos = [e["estatuto"] for fam in inst["familias"].values() for e in fam]
    itens.append({"item": "nenhuma instância marcada como universal",
                  "ok": all(e in ("instancia", "parametro_exato") for e in estatutos), "n": len(estatutos)})
    base = "pesquisa/incognitas_20261230/"
    for f in ["results/rh_zeros.json", "results/rh_baez_duarte.json", "results/bsd.json",
              "results/pnp_hodge_beal.json", "results/ns_ym.json",
              "parametrico/results/rh_parametrico.json", "parametrico/results/outros_parametricos.json"]:
        itens.append({"item": f"resultado presente: {f}", "ok": os.path.exists(os.path.join(RAIZ, base + f))})
    rz = json.loads(ler(base + "results/rh_zeros.json"))
    itens.append({"item": "RH: contagem por integração = contagem na reta (mesma faixa)",
                  "ok": rz["zeros_por_integracao"] == rz["zeros_na_reta_por_Z"]})
    bsd = json.loads(ler(base + "results/bsd.json"))
    itens.append({"item": "BSD: postos analíticos 0,1,2,3 nas quatro curvas",
                  "ok": [bsd[k]["posto_analitico_r"] for k in ("11a1", "37a1", "389a1", "5077a1")] == [0, 1, 2, 3]})
    return itens


def main():
    res = {"provenance": provenance(), "empiricalValidation": empirical()}
    res["ok"] = all(i["ok"] for grupo in ("provenance", "empiricalValidation") for i in res[grupo])
    print(json.dumps(res, ensure_ascii=False, indent=1))
    sys.exit(0 if res["ok"] else 1)


if __name__ == "__main__":
    main()
