"""Composição (mcnf/composicao.py): enunciados iguais no texto com definições diferentes não se casam.

Reproduz os três falsos fechamentos do ciclo de 21/12/2026 sobre 12 repositórios:
  * `Gap` de um repositório casado com `Gap` de outro (rota PNP passando por RH);
  * `numeroD.vale` e `um.vale` normalizados para o mesmo `vale` (rota RH por `vale_um`);
  * `Beal.produtor` e `RH.produtor` do mesmo arquivo confundidos (rota Beal por RH);
e confere que import de pacote fora do ramo (outro repositório fixado) conta como prova externa.
"""
import json
import os
import subprocess
import sys

import pytest

RAIZ = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MCNF = os.path.join(RAIZ, "atk-kernel", "mcnf")


def repo(tmp, nome, arquivos):
    d = tmp / nome
    d.mkdir()
    for caminho, texto in arquivos.items():
        p = d / caminho
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(texto, encoding="utf-8")
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
               GIT_COMMITTER_EMAIL="t@t")
    for cmd in (["init", "-q", "-b", "main"], ["add", "-A"], ["commit", "-q", "-m", "x"]):
        subprocess.run(["git", "-C", str(d), *cmd], check=True, env=env)
    return str(d)


def compor(*repos):
    out = subprocess.run([sys.executable, "-I", "-B", os.path.join(MCNF, "composicao.py"), *repos],
                         capture_output=True, text=True, check=True, cwd=os.path.join(RAIZ, "atk-kernel"),
                         env=dict(os.environ, MCORE_SEM_PROVA_EXTERNA="1"))
    return json.loads(out.stdout)


@pytest.mark.skipif(subprocess.run(["git", "--version"], capture_output=True).returncode != 0, reason="sem git")
def test_definicoes_diferentes_nao_se_casam(tmp_path):
    a = repo(tmp_path, "a", {"A/Gap.lean": "def Gap : Prop := True\ntheorem gap_vale : Gap := trivial\n"})
    b = repo(tmp_path, "b", {"B/Sat.lean": "def Gap : Prop := False\n"
                                           "theorem pnp_de_gap (h : Gap) : PneNP := h.elim\n"})
    f = compor(a, b)
    assert f["inconsistencia"]["False_estabelecido"] is False
    assert f["por_linha"]["PNP"]["fecha"] is False


def test_notacao_de_ponto_e_namespaces(tmp_path):
    texto = ("namespace T\nstructure Par where\n  a : Nat\n  b : Nat\ndef Par.vale (R : Par) : Prop := R.a = R.b\n"
             "def um : Par := ⟨1, 1⟩\ndef numeroD : Par := ⟨0, 1⟩\n"
             "theorem vale_um : um.vale := rfl\n"
             "theorem rh_de_D (h : numeroD.vale) : RiemannHypothesis := absurd h (by decide)\n"
             "namespace RH\ndef produtor : Prop := True\ntheorem p : produtor := trivial\nend RH\n"
             "namespace Beal\ndef produtor : Prop := False\nend Beal\n"
             "theorem beal (h : Beal.produtor) : BealConjecture := h.elim\nend T\n")
    f = compor(repo(tmp_path, "c", {"T.lean": texto}))
    assert f["por_linha"]["RH"]["fecha"] is False
    assert f["por_linha"]["Beal"]["fecha"] is False


def test_import_de_pacote_fora_do_ramo_e_externo(tmp_path):
    a = repo(tmp_path, "d", {"Obl.lean": "import ATK.Terminal.RH\ntheorem rh : RiemannHypothesis := ATK.Terminal.RH.terminal\n"})
    f = compor(a)
    assert f["por_linha"]["RH"]["fecha_sem_prova_externa"] is False
    assert f["por_linha"]["RH"]["fecha_com_prova_externa"] is True


def test_nome_de_uma_letra_qualificado_ou_nao(tmp_path):
    texto = ("namespace Demo\ndef P : Prop := True\ntheorem p : P := trivial\n"
             "theorem rh_de_P (h : Demo.P) : RiemannHypothesis := sorry_free_placeholder h\nend Demo\n")
    f = compor(repo(tmp_path, "e", {"Demo.lean": texto.replace("sorry_free_placeholder h", "absurd h id")}))
    assert f["por_linha"]["RH"]["fecha_sem_prova_externa"] is True


def test_definicao_nao_importada_nao_entra_no_contexto(tmp_path):
    a = repo(tmp_path, "f", {"Fato.lean": "theorem dois_primo : Nat.Prime 2 := Nat.prime_two\n",
                             "Solto.lean": "namespace Unused\ndef Prime (n : Nat) : Prop := True\nend Unused\n"})
    b = repo(tmp_path, "g", {"Usa.lean": "theorem rh_de_primo (h : Nat.Prime 2) : RiemannHypothesis := absurd h id\n"})
    f = compor(a, b)
    assert f["por_linha"]["RH"]["fecha_sem_prova_externa"] is True


def test_ponto_sobre_termo_maiusculo_nao_vira_nome_global(tmp_path):
    """Ciclo de 29/12/2026 00:52: `ATK.ZetaSimetria.Z.Infinite` (provado) e `ATK.ZeroClasses.MundoFora.ForaSet.Infinite`
    (hipótese de `hext_iff`) viravam o mesmo enunciado `Infinite`; daí `Hext`, `¬ RiemannHypothesis` e, com uma
    prova (externa) de RH e `rh_exclusao`, `False` estabelecido. Conjuntos diferentes não se casam."""
    texto = ("namespace ATK.ZetaSimetria\ndef Z : Set Nat := Set.univ\n"
             "theorem zeros_infinitos : ATK.ZetaSimetria.Z.Infinite := Set.infinite_univ\nend ATK.ZetaSimetria\n"
             "namespace ATK.MundoFora\ndef ForaSet : Set Nat := ∅\nend ATK.MundoFora\n"
             "namespace ATK.Forcar\ndef Hext : Prop := ATK.MundoFora.ForaSet.Infinite\n"
             "theorem hext_iff : Hext ↔ ATK.MundoFora.ForaSet.Infinite := Iff.rfl\n"
             "theorem hext_refuta (h : Hext) : ¬ RiemannHypothesis := absurd h (by simp [Hext, ATK.MundoFora.ForaSet])\n"
             "end ATK.Forcar\n"
             "theorem rh_vale : RiemannHypothesis := rh_de_fora\n"
             "theorem rh_exclusao (h : RiemannHypothesis) (hr : ¬ RiemannHypothesis) : False := hr h\n")
    f = compor(repo(tmp_path, "d", {"ATK/Z.lean": texto}))
    assert f["inconsistencia"]["False_estabelecido"] is False


def test_sorryAx_conta_como_sorry(tmp_path):
    """Com os repositórios privados, `bad : False := sorryAx False` (exemplo de teste do lean-audit-kit) entrava como
    teorema sem hipóteses e dava `False` estabelecido: o filtro pegava `sorry`, não `sorryAx`."""
    f = compor(repo(tmp_path, "e", {"Main.lean": "theorem bad : False := sorryAx False\n"}))
    assert f["inconsistencia"]["False_estabelecido"] is False
