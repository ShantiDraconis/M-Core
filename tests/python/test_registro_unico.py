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


def test_unir_preserva_registro_do_ciclo_sem_nulos():
    import sys
    sys.path.insert(0, os.path.join(RAIZ, "atk-kernel", "mcnf"))
    import registro_unico as R
    novo = {"schema": "mcore.registro.v1/estado", "FINAL_ROOT": {"tipo": "V2", "estado": "OPEN_MATH"},
            "lacunas_ClosedMathReal": [{"campo": "rh", "obrigacao": "O1m", "estado": "OPEN_MATH"}],
            "itens": [{"x": 1}], "regra": "kernel"}
    ciclo = {"atualizado": "2026-12-21", "FINAL_ROOT": {"tipo": "espelho", "testemunha_construida": False},
             "auditor_kernel": {"FINAL_ROOT": None}, "lacunas": [{"id": "O1", "campo": "rh", "V/F/C/N": [0, 0, 0, 100]}],
             "itens": [{"id": "E1"}], "regra": "reprodutível"}
    u = R.unir(novo, ciclo)
    R.sem_nulos(u, "u")
    assert u["FINAL_ROOT"]["tipo"] == "V2" and u["FINAL_ROOT"]["tipo_espelho_ATK"] == "espelho"
    assert u["FINAL_ROOT"]["testemunha_construida"] is False and u["atualizado"] == "2026-12-21"
    assert u["auditor_kernel"]["FINAL_ROOT"] == "OPEN_MATH" and u["regra_ciclo"] == "reprodutível"
    assert u["lacunas"][0]["estado"] == "OPEN_MATH" and u["lacunas"][0]["V/F/C/N"] == [0, 0, 0, 100]
    assert {"x": 1} in u["itens"] and any(i.get("id") == "E1" for i in u["itens"])
    assert R.unir(novo, u) == u


def test_fila_tem_motor_ramo_checkpoint_e_evidencia():
    """DC-013: cada tarefa da fila diz quem faz, em que ramo, onde parou, do que depende e que evidência já existe."""
    q = carregar("AGENT_TASK_QUEUE.json")
    h = carregar("AGENT_HANDOFF.json")
    lista = h["motores"]["lista"]
    for t in q["tarefas"]:
        for parte in ("prova", "refutacao"):
            m = t["motores"][parte]
            assert m["responsavel"] == "livre" or m["responsavel"] in lista
            if m["responsavel"] != "livre" and "retida_por" not in m:
                assert lista[m["responsavel"]]["disponibilidade"] == "DISPONIVEL"
            assert m["ramo"].endswith(t["id"].lower()) or m["ramo"].endswith(t["id"].lower() + "-refutacao")
        assert t["independente"] == (not t["dependencias"])
        assert t["checkpoint"] and t["evidencias"]["registro"] == "registro/EVIDENCE_REGISTRY.json"


def test_closed_math_por_teorema_so_com_kernel():
    """Cada teorema que um índice do FINAL_ROOT dá como CLOSED_MATH aparece uma vez, com resultado OK do kernel."""
    g = carregar("GLOBAL_STATE.json")
    c = g["CLOSED_MATH_por_teorema"]
    nomes = [x["teorema"] for x in c]
    assert len(nomes) == len(set(nomes))
    for x in c:
        assert x["kernel"] == "OK" and x["axiomas_padrao"], x["teorema"]
        assert x["papeis"] and x["linha"] > 0


def test_dc014_pesquisa_direta_preserva_dependencias():
    """A alternativa direta não herda retenção de uma rota nem certifica a obrigação."""
    q = carregar("AGENT_TASK_QUEUE.json")
    g = carregar("GLOBAL_STATE.json")
    lista = carregar("AGENT_HANDOFF.json")["motores"]["lista"]
    for t in q["tarefas"]:
        a = t["pesquisa_alternativa"]
        o = g["obrigacoes"][t["obrigacao"]]
        assert a["permitida"] is True
        assert a["alvo"] == o["enunciado_lean"]
        assert a["dependencias_da_rota_existente"] == t["dependencias"]
        assert a["exige_prova_interna_kernel"] is True
        assert t["estado_da_obrigacao"] == o["estado"]
        m = a["motor"]
        assert "retida_por" not in m
        assert m["ramo"].endswith(t["id"].lower() + "-direta")
        assert m["responsavel"] == "livre" or lista[m["responsavel"]]["disponibilidade"] == "DISPONIVEL"
