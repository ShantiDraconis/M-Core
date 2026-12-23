#!/usr/bin/env python3
"""Registro permanente das execuções dos pacotes externos (provas de terceiros compiladas no CI).

Gera registro/EXECUCOES_EXTERNAS_<data>.json a partir da API do GitHub (gh api) e dos próprios
pacotes do repositório (lean-toolchain, lakefile, README). Responde de uma vez a pergunta
"o atk-fermat / a prova da OpenAI / o flt-regular já rodaram, onde, com que Mathlib e axiomas?".

Uso (na raiz do repo):  python3 scripts/execucoes_externas.py
"""
import datetime
import json
import re
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
GH = "repos/ShantiDraconis/M-Core"

PACOTES = [
    {"pacote": "atk-kernel/externo", "workflow": "atk-externo.yml",
     "prova_de": "OpenAI, openai/math 1581d4c: ζ(s) ≠ 0 para Re s > 7/8 (quasi-RH)",
     "teoremas": ["OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re", "ATKExterno.quasiRH",
                  "ATKExterno.rh_iff_faixa", "ATKExterno.rh_de_faixa"],
     "descarrega_no_atk": "ATK.QuasiRiemann.QuasiRH (hipótese de rh_iff_faixa_sete_oitavos)"},
    {"pacote": "atk-ns", "workflow": "atk-ns.yml",
     "prova_de": "OpenAI, openai/NavierStokesAndEuler 8937a8f: alternativas (C) e (D) do Clay",
     "teoremas": ["AtkNS.clayC", "AtkNS.clayD", "AtkNS.clayNS"],
     "descarrega_no_atk": "nenhuma hipótese dos elos condicionais: a obrigação O3 do ATK é a alternativa (A)"},
    {"pacote": "auditorias/openai-ns", "workflow": "auditoria-openai-ns.yml",
     "prova_de": "OpenAI, openai/NavierStokesAndEuler f9e8bc5: auditoria independente de (C) e (D)",
     "teoremas": ["NavierStokes.Comparator.navier_stokes_breakdown_R3",
                  "NavierStokes.Comparator.navier_stokes_breakdown_periodic"],
     "descarrega_no_atk": "nenhuma (mesmo motivo de atk-ns)"},
    {"pacote": "atk-flt", "workflow": "atk-flt.yml",
     "prova_de": "flt-regular (Brasca et al.): FLT para primos regulares; Beal com p | mdc",
     "teoremas": ["ver atk-flt/README.md"],
     "descarrega_no_atk": "já incorporado no próprio atk-kernel (ATK/FltRegular, ATK.FermatRegular), compilado no build do kernel"},
    {"pacote": "atk-fermat", "workflow": "atk-fermat.yml",
     "prova_de": "Anthropic, anthropics/fermats-last-theorem 6e837e7: FermatLastTheorem completo",
     "teoremas": ["ATK.Fermat.fermat", "ATK.Fermat.beal_de_mdc_ge_tres_incondicional",
                  "ATK.Fermat.beal_iff_residual_incondicional"],
     "descarrega_no_atk": "FermatLastTheorem (5 elos de Beal) — só se compilado; outra Mathlib (v4.33.0), não importável no atk-kernel"},
]


def gh(path):
    r = subprocess.run(["gh", "api", path], capture_output=True, text=True)
    if r.returncode != 0:
        return {}
    return json.loads(r.stdout)


def pin(pacote):
    d = REPO / pacote
    out = {"lean": "", "mathlib": ""}
    tc = d / "lean-toolchain"
    if tc.exists():
        out["lean"] = tc.read_text().strip()
    for nome in ("lake-manifest.json",):
        p = d / nome
        if p.exists():
            for pk in json.loads(p.read_text()).get("packages", []):
                if pk.get("name") == "mathlib":
                    out["mathlib"] = pk.get("rev", "")
    if not out["mathlib"]:
        for lf in (d / "lakefile.toml", d / "lakefile.lean"):
            if lf.exists():
                txt = lf.read_text()
                m = re.findall(r'name = "mathlib"[^\[]*?rev = "([0-9a-f]{7,40}|v[\d.]+[-\w]*)"', txt, re.S)
                if m:
                    out["mathlib"] = m[-1]
    return out


def resultado_readme(pacote):
    for nome in ("README.md",):
        p = REPO / pacote / nome
        if p.exists():
            txt = p.read_text(encoding="utf-8")
            m = re.search(r"## Resultado\n+(.+?)(\n## |\Z)", txt, re.S)
            if m:
                return " ".join(m.group(1).split())[:1500]
    return "sem seção de resultado no README"


def main():
    kernel_pin = pin("atk-kernel")
    itens = []
    for pk in PACOTES:
        runs = gh(f"{GH}/actions/workflows/{pk['workflow']}/runs?per_page=100")
        lista = runs.get("workflow_runs", [])
        sucesso = [r for r in lista if r.get("conclusion") == "success"]
        p = pin(pk["pacote"])
        estado = ("CERTIFICADO_NO_CI" if sucesso else
                  ("EXECUTADO_SEM_SUCESSO" if lista else "NUNCA_EXECUTADO"))
        itens.append({
            **pk,
            "lean_do_pacote": p["lean"] or "não fixado no pacote",
            "mathlib_do_pacote": p["mathlib"] or "não fixada no pacote",
            "mesma_mathlib_do_atk_kernel": bool(p["mathlib"]) and p["mathlib"] == kernel_pin["mathlib"],
            "execucoes_total": runs.get("total_count", 0),
            "execucoes_com_sucesso": [{"id": r["id"], "commit": r["head_sha"], "data": r["created_at"],
                                       "url": r["html_url"]} for r in sucesso],
            "estado": estado,
            "resultado_registrado_no_readme": resultado_readme(pk["pacote"]),
        })
    out = {
        "schema": "mcore.execucoes-externas.v1",
        "gerado_em": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%MZ"),
        "atk_kernel": {"lean": kernel_pin["lean"], "mathlib": kernel_pin["mathlib"]},
        "onde_se_procurou": [
            "GitHub Actions do M-Core: todas as execuções de cada workflow (gh api .../actions/workflows/<wf>/runs)",
            "README de cada pacote (seção Resultado)",
            "Railway, projeto Shanti Draconis - M-Core: nenhum serviço compila atk-fermat (lista de serviços em 23/12/2026)",
            "docs/FINAL_ROOT_EXTERNAL_RESULTS_2026.json e docs/FINAL_ROOT_HISTORICAL_CERTIFICATE_RECONCILIATION_010.json",
        ],
        "regra": "provas externas são referência; não fecham elo do FINAL_ROOT dentro do atk-kernel. Um certificado de CI vale para a Mathlib do pacote; com Mathlib diferente da do atk-kernel o teorema não é importável no build do kernel sem porte.",
        "pacotes": itens,
    }
    dst = REPO / "registro" / f"EXECUCOES_EXTERNAS_{datetime.date.today().strftime('%Y%m%d')}.json"
    dst.write_text(json.dumps(out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(dst, [(i["pacote"], i["estado"]) for i in itens])


if __name__ == "__main__":
    main()
