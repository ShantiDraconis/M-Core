"""registro/: sem NULL, só estados permitidos, VERIFIED só com resultado de kernel."""
import json
import os

RAIZ = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
REG = os.path.join(RAIZ, "registro")


def carregar(n):
    return json.load(open(os.path.join(REG, n), encoding="utf-8"))


def nulos(x, onde=""):
    if x is None:
        return [onde]
    if isinstance(x, dict):
        return [p for k, v in x.items() for p in nulos(v, f"{onde}.{k}")]
    if isinstance(x, list):
        return [p for i, v in enumerate(x) for p in nulos(v, f"{onde}[{i}]")]
    return []


def test_sem_nulos():
    for n in os.listdir(REG):
        if n.endswith(".json"):
            assert nulos(carregar(n), n) == []


def test_estados_e_kernel():
    g = carregar("GLOBAL_STATE.json")
    permitidos = set(g["estados_permitidos"])
    for o in g["obrigacoes"].values():
        assert o["estado"] in permitidos
        if o["estado"] in ("VERIFIED", "CLOSED_MATH"):
            assert any(e["designado"] and e["resultado_kernel"] == "OK" and e["axiomas_padrao"]
                       and e["fonte_inalterada"] and not e["fecho_alterado_ou_nao_auditado"]
                       for e in o["evidencia_kernel"])
        assert o["CertValid"] == (o["estado"] in ("VERIFIED", "CLOSED_MATH"))
    assert g["FINAL_ROOT"]["CLOSED_MATH"]["estado"] != "CLOSED_MATH" or g["FINAL_ROOT"]["CLOSED_MATH"]["portao_existe"]
    v = g["FINAL_ROOT"]["condicoes_VERIFIED_INDEX"]
    assert len(v) == 7


def test_evidencia_railway_sem_nulos_e_separada_de_verified():
    for n in ("RAILWAY_BUILDS_BRUTOS.json", "RAILWAY_KERNEL_EVIDENCE.json"):
        assert not nulos(carregar(n)), n
    ev = carregar("RAILWAY_KERNEL_EVIDENCE.json")
    estados = {i["estado"] for i in ev["modulos"]}
    assert "VERIFIED" not in estados and "CLOSED_MATH" not in estados
    for i in ev["modulos"]:
        if i["estado"] == "COMPILADO_NO_KERNEL":
            assert i["evidencia"]["commit"] and i["evidencia"]["implantacao"]
