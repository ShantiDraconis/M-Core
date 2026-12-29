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
    """Todo o escopo: JSON no lugar, fixados, JSONL e laterais (YAML, CSV, TSV, configuração de ferramenta)."""
    assert V.main(["vetor_estrutural.py", "verificar", "--escopo"]) == 0
    esc = json.load(open(V.ESCOPO, encoding="utf-8"))
    for nome in esc["arquivos"]:
        for v in V.verificar_contagem(json.load(open(os.path.join(RAIZ, nome), encoding="utf-8"))):
            componentes_honestos(v)
    for nome in esc.get("laterais", {}):
        lat = os.path.join(V.LATERAIS, nome + ".json")
        if os.path.exists(lat):
            for v in json.load(open(lat, encoding="utf-8"))["vetores"].values():
                componentes_honestos(v)


def test_csv_celula_vazia_agrupada(tmp_path):
    f = tmp_path / "t.csv"
    f.write_text("id,status,valor,missing_condition\n1,ok,3,\n2,aberto,NaN,\n3,ok,4,x\n", encoding="utf-8")
    vet = V.vetores_de_arquivo(str(f), "t.csv", "csv")
    vazio = vet["/vazio/missing_condition"]
    assert vazio["projecao_escalar"]["linhas"] == [0, 1] and vazio["projecao_escalar"]["contagem"] == 2
    assert vazio["contexto_na_fonte"]["status_nas_linhas"] == {"ok": 1, "aberto": 1}
    assert "/1/valor" in vet and vet["/1/valor"]["projecao_escalar"]["valor"] == "NaN"
    for v in vet.values():
        componentes_honestos(v)
        assert not V._tem_null(v)


def test_valor_convencional_e_configuracao():
    doc = {"divergem": ["0/0"], "mathlib_valor_lixo": {"0/0": 0, "2/1": 2}}
    out = V.vetorizar(doc, "conv.json")
    v = out["mathlib_valor_lixo_vetores"]["0/0"]
    assert v["classe_da_lacuna"] == "valor_convencional" and "div_zero" in v["convencoes"]["mathlib"]
    assert "2/1" not in out["mathlib_valor_lixo_vetores"]
    assert V.remover_vetores(out) == doc
    lake = V.vetorizar({"packages": [{"name": "mathlib", "subDir": None}]}, "x/lake-manifest.json")
    sub = lake["packages"][0]["subDir_vetor"]
    assert sub["classe_da_lacuna"] == "configuracao_ferramenta" and sub["v"]["estado"] == "determinado"


def test_fixados_intactos():
    """O sha256 gravado nos manifestos continua batendo: o arquivo fixado não foi tocado."""
    esc = json.load(open(V.ESCOPO, encoding="utf-8"))
    for nome, por in esc.get("fixados", {}).items():
        sha = V.sha256_arquivo(os.path.join(RAIZ, nome))
        assert any(sha in open(os.path.join(RAIZ, p), encoding="utf-8", errors="ignore").read() for p in por), nome


def test_manifestos_de_integridade_valem_para_o_escopo():
    """Nenhum arquivo vetorizado no lugar pode estar num SHA256SUMS ou *.sha256 com hash diferente."""
    import subprocess
    esc = json.load(open(V.ESCOPO, encoding="utf-8"))
    no_lugar = set(esc["arquivos"]) | set(esc.get("jsonl", []))
    arqs = subprocess.run(["git", "ls-files"], cwd=RAIZ, capture_output=True, text=True).stdout.split("\n")
    quebrados = []
    for m in arqs:
        if not (os.path.basename(m) == "SHA256SUMS" or m.endswith(".sha256")):
            continue
        for linha in open(os.path.join(RAIZ, m), encoding="utf-8", errors="ignore"):
            partes = linha.split()
            if len(partes) != 2 or len(partes[0]) != 64:
                continue
            alvo = os.path.normpath(os.path.join(os.path.dirname(m), partes[1].lstrip("*")))
            if alvo in no_lugar and V.sha256_arquivo(os.path.join(RAIZ, alvo)) != partes[0]:
                quebrados.append((m, alvo))
    assert quebrados == []


def test_alvo_explicito_fixado_nao_e_reescrito():
    esc = json.load(open(V.ESCOPO, encoding="utf-8"))
    nome = sorted(esc["fixados"])[0]
    caminho = os.path.join(RAIZ, nome)
    antes = open(caminho, "rb").read()
    assert V.main(["vetor_estrutural.py", "aplicar", caminho]) == 0
    assert open(caminho, "rb").read() == antes
