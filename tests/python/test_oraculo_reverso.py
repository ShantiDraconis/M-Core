"""Oráculo reverso e certificado por problema: sem nulos, só estados permitidos, nada promovido sem kernel."""
import json
import os

RAIZ = os.path.join(os.path.dirname(__file__), "..", "..")
ESTADOS = {"OPEN_MATH", "PARAMETER_UNRESOLVED", "WITNESS_REQUIRED", "PROOF_REQUIRED", "VERIFICATION_REQUIRED",
           "REFUTED", "VERIFIED", "CLOSED_MATH"}


def _sem_nulos(x):
    if x is None:
        return False
    if isinstance(x, dict):
        return all(_sem_nulos(v) for v in x.values())
    if isinstance(x, list):
        return all(_sem_nulos(v) for v in x)
    return True


def test_oraculo():
    d = json.load(open(os.path.join(RAIZ, "registro/ORACULO_REVERSO.json"), encoding="utf-8"))
    assert _sem_nulos(d)
    assert len(d["campos"]) == 14
    for c in d["campos"]:
        assert c["estado"] in ESTADOS
        if c["estado"] == "VERIFIED":
            assert c["saida"]["descarregado_por"] != "nenhum_arquivo_aceito" or c["entrada"]["obrigacao"] in ("B3",)
    ts = d["testes_T01_T30"]
    assert [t["id"] for t in ts] == [f"T{i:02d}" for i in range(1, 31)]
    for t in ts:
        assert t["portao_sequencial"] is False and t["estado"] in ESTADOS
        if t["estado"] == "VERIFIED":
            assert t["criterio_reproduzivel"] and t["evidencia"]


def test_certificado_por_problema():
    g = json.load(open(os.path.join(RAIZ, "registro/GLOBAL_STATE.json"), encoding="utf-8"))
    for lid, l in g["linhas"].items():
        c = l["certificacao_individual"]
        assert {r["tipo"] for r in c["rotas"]} == {"direta", "lacunas"}
        for r in c["rotas"]:
            if r["tipo"] == "direta" and r["certifica"]:
                assert r["evidencia_kernel_ok"] and not r["imports_fora_do_nucleo"]
