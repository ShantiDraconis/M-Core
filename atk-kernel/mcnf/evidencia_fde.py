#!/usr/bin/env python3
"""Valor de evidência (Belnap/Veritas) de cada obrigação e de cada problema, calculado dos certificados.

Camada FDE: organiza a evidência, não fecha enunciado clássico (ATK.EvidenciaCertificados).
- formal: só o kernel. Prova certificada ↦ (1,0); refutação certificada ↦ (0,1); parcial no kernel ↦ (½,0);
  nada ↦ (0,0) = ausência de evidência, não falsidade.
- literatura e numérico: colunas próprias, sem valor de prova formal.
- problema: o valor do enunciado vem do resíduo pela transferência exata demonstrada (resolucao.TRANSFERENCIAS);
  sem transferência exata, o problema fica (0,0) mesmo com peças provadas.
- (1,1): nunca prova e refutação do mesmo enunciado sob as mesmas hipóteses (`nunca_ambos`); é classificado como
  diferença de modelos, de formulações ou de forças de evidência, e pede auditoria.
FINAL_ROOT_FDE é auxiliar: não é condição para fechar nada.

Uso (da raiz do repositório): python3 atk-kernel/mcnf/evidencia_fde.py [saida.json]
"""
import json
import os
import sys

AQUI = os.path.dirname(os.path.abspath(__file__))
KERNEL = os.path.dirname(AQUI)
RAIZ = os.path.dirname(KERNEL)
sys.path.insert(0, AQUI)
from resolucao import TRANSFERENCIAS  # noqa: E402

FORMAL = {"PROVADA_NO_KERNEL": (1, 0), "CLOSED": (1, 0), "REFUTADA_NO_KERNEL": (0, 1), "REFUTED": (0, 1),
          "PARCIAL_NO_MODELO_DO_LANE": (0.5, 0), "PARTE_DO_POSTO_NO_KERNEL": (0.5, 0)}
LITERATURA = {"PUBLICADA_NAO_FORMALIZADA", "PARCIAL_NO_MODELO_DO_LANE"}
# Diferenças de modelo já certificadas no kernel: o enunciado PARAMÉTRICO vale num modelo e falha noutro.
DIFERENCA_DE_MODELOS = [
    {"linha": "Navier–Stokes", "teorema": "ATK.FinalRoot.ns_depende_do_modelo"},
    {"linha": "P vs NP", "teorema": "ATK.FinalRoot.pnp_depende_do_modelo"},
    {"linha": "Hodge", "teorema": "ShantiDraconis.Lote004.Hodge.hodge_depende_do_modelo (lote-004 MC07)"},
    {"linha": "Yang–Mills", "teorema": "ShantiDraconis.Lote004.YM.ym_depende_do_modelo (lote-004 MC08)"},
]
# Espaço de obstrução de cada problema (ATK.Obstrucoes): enunciado ⟺ obstrução vazia; habitante = refutação.
OBSTRUCAO = {
    "Riemann": {"lean": "ATK.Obstrucoes.inf_zero_iff_sem_obstrucao + ATK.NecessidadeRH.rh_iff_iInf_DN",
                "refutacao": "ε > 0 com ε ≤ D_N para todo N"},
    "Beal": {"lean": "ATK.Obstrucoes.ObstrucaoBeal / beal_iff_sem_obstrucao / refuta_beal",
             "refutacao": "(a,b,c,x,y,z) com x,y,z > 2, a^x + b^y = c^z e mdc(a,b,c) = 1"},
    "Navier–Stokes": {"lean": "ATK.Obstrucoes.ObstrucaoNS / ns_iff_sem_obstrucao",
                      "refutacao": "dado admissível sem solução suave global"},
    "P vs NP": {"lean": "ATK.Obstrucoes.pnp_iff_sem_obstrucao (dado Cook–Levin)", "refutacao": "SAT ∈ P"},
    "Hodge": {"lean": "ATK.Obstrucoes.ObstrucaoHodgeMeio / hodge_iff_sem_obstrucao_meio (dado B5)",
              "refutacao": "classe de Hodge não algébrica com 2 ≤ p e p + 2 ≤ dim X"},
    "BSD": {"lean": "ATK.Obstrucoes.ObstrucaoBSDResiduo / bsd_iff_sem_obstrucao_residuo (dado B6)",
            "refutacao": "curva com posto analítico ≥ 2 e posto diferente, ou fórmula refinada falhando"},
    "Yang–Mills": {"lean": "ATK.Obstrucoes.ObstrucaoYM / ym_iff_sem_obstrucao",
                   "refutacao": "grupo compacto simples sem teoria quântica com lacuna positiva"},
}
DIFERENCA_DE_FORMULACOES = [
    {"o_que": "R111 forma 1 (o ponto de encontro I dá final verdadeiro)", "teorema": "R111_forma1_refutada", "valor": [0, 1]},
]


def nome(v):
    return {(0, 0): "Nada", (1, 0): "V", (0, 1): "F", (1, 1): "Ambos", (0.5, 0): "V½"}.get(tuple(v), str(v))


def main(saida):
    obrig = json.load(open(os.path.join(KERNEL, "scripts", "obligations.json")))["obligations"]
    numerico = json.load(open(os.path.join(RAIZ, "registro", "RESOLUCAO_100.json")))["por_problema"]
    linhas = []
    for o in obrig:
        v = FORMAL.get(o["status"], (0, 0))
        linhas.append({"obrigacao": o["id"], "problema": o["problem"], "estado": o["status"], "formal": list(v),
                       "valor": nome(v), "literatura": o["status"] in LITERATURA, "referencia": o.get("ref", "")})
    problemas = {}
    for prob, ts in TRANSFERENCIAS.items():
        exata = next((t for t in ts if t["residuo_exato"]), None)
        residuos = {l["obrigacao"]: l for l in linhas if exata and l["obrigacao"] in exata["residuo"]}
        if exata and residuos and all(l["formal"] == [1, 0] for l in residuos.values()):
            v = (1, 0)
        elif exata and any(l["formal"] == [0, 1] for l in residuos.values()):
            v = (0, 1)
        else:
            v = (0, 0)
        problemas[prob] = {"valor_formal": list(v), "valor": nome(v),
                           "via": exata["teorema"] if exata else "sem transferência exata (só suficiência)",
                           "residuo": exata["residuo"] if exata else [t["residuo"] for t in ts],
                           "numerico_arquivos": len(numerico.get(prob, {}).get("tendencia", {}).get("arquivos", [])),
                           "obstrucao": OBSTRUCAO.get(prob),
                           "nota": "numérico e literatura não contam como prova"}
    acc = (max(p["valor_formal"][0] for p in problemas.values()), max(p["valor_formal"][1] for p in problemas.values()))
    out = {"definicao": __doc__.split("\n\n")[1].strip(),
           "obrigacoes": linhas, "problemas": problemas,
           "conflitos_1_1": {"contradicao_mesmas_hipoteses": [],
                             "diferenca_de_modelos": DIFERENCA_DE_MODELOS,
                             "diferenca_de_formulacoes": DIFERENCA_DE_FORMULACOES,
                             "diferenca_de_forca_de_evidencia": [l["obrigacao"] for l in linhas if l["literatura"]],
                             "regra": "ATK.EvidenciaCertificados.nunca_ambos: o mesmo enunciado nunca acumula (1,1) no kernel"},
           "FINAL_ROOT_FDE_auxiliar": {"acumulo_dos_7": nome(acc), "papel": "auxiliar de investigação; não é condição de fechamento"},
           "FINAL_ROOT_classico": "0/7 testemunhas", "certificate_issued": False}
    json.dump(out, open(saida, "w"), ensure_ascii=False, indent=1)
    print("SHANTI_EVIDENCIA_FDE " + json.dumps({p: x["valor"] for p, x in problemas.items()}, ensure_ascii=False))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(RAIZ, "registro", "EVIDENCIA_FDE.json"))
