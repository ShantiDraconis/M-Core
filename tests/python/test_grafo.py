"""mcnf/grafo.py: SCC, origem e regra de equivalência (↔ não é ciclo)."""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                                "atk-kernel", "mcnf"))
import grafo  # noqa: E402


def test_scc():
    adj = {"a": {"b"}, "b": {"c"}, "c": {"a"}, "d": {"a"}}
    comps = grafo.scc(list(adj), adj)
    assert len(comps) == 1 and set(comps[0]) == {"a", "b", "c"}


def test_origem():
    assert grafo.origem("m-core-beal lean/MCore/OpenMath/BealQ10.lean") == "Beal"
    assert grafo.origem("M-Core atk-kernel/ATK/NecessidadeRH.lean") == "RH"
    assert grafo.origem("M-Core atk-kernel/ATK/Veritas.lean") == "fundamentos"


def _regra(prem, conc, teo, tipo="implicacao"):
    return {"premissas": tuple(prem), "conclusao": conc, "tipo": tipo,
            "reg": {"teorema": teo, "repo": "r.git", "ramo": "main", "arquivo": "A.lean", "importa_prova_externa": False}}


def _analisar(fatos, regras, monkeypatch):
    monkeypatch.setattr(grafo.K, "coletar", lambda repos: (1, fatos, {}, {"RH": {("RH", "enunciado")},
                                                                         "PNP": {("PNP", "enunciado")}}, regras, 0))
    return grafo.analisar([])


def test_iff_em_ciclo_maior_e_reportado(monkeypatch):
    regras = [_regra(["A"], "B", "ab", "equivalencia"), _regra(["B"], "A", "ab", "equivalencia"),
              _regra(["B"], "C", "bc"), _regra(["C"], "A", "ca")]
    g = _analisar({}, regras, monkeypatch)
    assert g["ciclos_de_declaracoes"]["componentes"] == 1


def test_iff_sozinho_nao_e_ciclo(monkeypatch):
    regras = [_regra(["H", "A"], "B", "iff_cond", "equivalencia"), _regra(["H", "B"], "A", "iff_cond", "equivalencia")]
    g = _analisar({}, regras, monkeypatch)
    assert g["ciclos_de_declaracoes"]["componentes"] == 0


def test_ciclo_ancorado_por_fora(monkeypatch):
    reg = {"teorema": "x", "repo": "r.git", "ramo": "main", "arquivo": "X.lean", "importa_prova_externa": False}
    regras = [_regra(["X"], "A", "xa"), _regra(["A"], "B", "ab"), _regra(["B"], "A", "ba")]
    g = _analisar({"X": reg}, regras, monkeypatch)
    assert g["ciclos_de_declaracoes"]["maiores"][0]["estabelecido_fora_do_ciclo"] is True


def test_rota_cruzada_nao_usa_a_propria_conclusao(monkeypatch):
    reg = {"teorema": "rh", "repo": "r.git", "ramo": "main", "arquivo": "R.lean", "importa_prova_externa": False}
    regras = [_regra(["RH"], "PNP", "rh_pnp"), _regra(["PNP"], "RH", "pnp_rh")]
    g = _analisar({"RH": reg}, regras, monkeypatch)
    rotas = g["rotas_condicionais_cruzadas"]["RH"]["rotas"]
    assert rotas and rotas[0]["premissas_abertas"] == ["PNP"]
