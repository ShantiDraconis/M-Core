"""Lei Universal de Integridade Vetorial: toda lacuna JSON do escopo tem o vetor V completo ao lado,
vinculado à projeção escalar, sem null e sem valor inventado; arquivos com sha256 fixado ficam intactos."""
import json
import os
import sys

RAIZ = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(RAIZ, "atk-kernel", "mcnf"))
import vetor_estrutural as V  # noqa: E402

ESTADOS_DE_COMPONENTE = {"determinado", "indeterminado", "nao_aplicavel", "indeterminada"}


def componentes_honestos(v):
    for c in V.COMPONENTES:
        comp = v[c]
        assert comp["estado"] in ESTADOS_DE_COMPONENTE, (c, comp)
        if comp["estado"] == "determinado":
            assert comp.get("base"), (c, comp)
        elif comp["estado"] == "indeterminado":
            assert comp.get("expressao") and comp.get("condicao_de_resolucao"), (c, comp)
        elif comp["estado"] == "nao_aplicavel":
            assert comp.get("motivo"), (c, comp)
        else:
            assert comp.get("enunciado") and comp.get("condicao_de_resolucao"), (c, comp)


def test_vetorizar_sintetico():
    doc = {
        "estados_permitidos": ["OPEN_MATH", "PARAMETER_UNRESOLVED"],
        "obrigacoes": [{"id": "O1", "estado": "PARAMETER_UNRESOLVED", "motivo": "kernel não rodou"}],
        "hipoteses": ["h1", "?"],
        "p": None,
        "valor_anterior": "UNDETERMINED",
        "ok": 3,
    }
    out = V.vetorizar(doc, "sintetico.json")
    assert V.remover_vetores(out) == doc                       # projeções intactas, operação reversível
    assert V.vetorizar(V.remover_vetores(out), "sintetico.json") == out   # idempotente
    assert "estados_permitidos_vetores" not in out             # vocabulário não é lacuna
    assert "valor_anterior_vetor" not in out                   # proveniência não é lacuna
    assert "ok_vetor" not in out
    v_estado = out["obrigacoes"][0]["estado_vetor"]
    assert v_estado["projecao_escalar"] == {"caminho": "/obrigacoes/0/estado", "valor": "PARAMETER_UNRESOLVED"}
    assert v_estado["D"]["valor"] == ["OPEN_MATH", "PARAMETER_UNRESOLVED"]
    assert "motivo=kernel não rodou" in v_estado["origem"]
    assert out["hipoteses_vetores"]["1"]["projecao_escalar"]["caminho"] == "/hipoteses/1"
    assert out["p_vetor"]["projecao_escalar"]["valor"] == "null"
    for v in (v_estado, out["hipoteses_vetores"]["1"], out["p_vetor"]):
        componentes_honestos(v)
        assert not V._tem_null(v)
    assert V.verificar(out) == []
    out["p"] = 2.5                                             # lacuna resolvida: vetor velho é detectado
    assert any("sem lacuna correspondente" in p for p in V.verificar(out))
    assert "p_vetor" not in V.vetorizar(V.remover_vetores(out), "sintetico.json")


def test_escopo_inteiro_vetorizado():
    esc = json.load(open(V.ESCOPO, encoding="utf-8"))
    problemas = []
    for nome in esc["arquivos"]:
        doc = json.load(open(os.path.join(RAIZ, nome), encoding="utf-8"))
        problemas += V.verificar(doc, nome)
        for v in V.verificar_contagem(doc):
            componentes_honestos(v)
    for nome, por in esc.get("fixados", {}).items():
        problemas += V.verificar_lateral(os.path.join(RAIZ, nome), nome, por)
    assert problemas == [], problemas[:20]


def test_fixados_intactos():
    """O sha256 gravado nos manifestos continua batendo: o arquivo fixado não foi tocado."""
    esc = json.load(open(V.ESCOPO, encoding="utf-8"))
    for nome, por in esc.get("fixados", {}).items():
        sha = V.sha256_arquivo(os.path.join(RAIZ, nome))
        assert any(sha in open(os.path.join(RAIZ, p), encoding="utf-8", errors="ignore").read() for p in por), nome
