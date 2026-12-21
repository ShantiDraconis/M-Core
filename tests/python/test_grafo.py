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
