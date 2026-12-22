"""Portão de provas: o único caminho para evidência de tipo "kernel".

O sistema aceita qualquer possibilidade como *suposição*. Este portão serve
para outra coisa: separar o que foi assumido do que foi checado. Uma prova
só vira certificado se o kernel do Lean a aceitar de verdade:

1. o arquivo compila sem erro;
2. nenhuma declaração usa `sorry` (o Lean sai com código 0 mesmo com sorry,
   por isso olhar só o código de saída não basta);
3. `#print axioms` lista apenas os três axiomas padrão do Lean
   (propext, Classical.choice, Quot.sound) — um `axiom` criado pelo usuário,
   `sorryAx` ou `Lean.ofReduceBool` (native_decide) reprova;
4. o teorema tem exatamente o enunciado registrado da afirmação (checado
   pelo próprio Lean com `example : <enunciado> := @teorema`), para que não
   se "prove a Hipótese de Riemann" provando `True`.

Segurança: o código submetido roda numa pasta temporária, com tempo e
memória limitados, sem variáveis de ambiente sensíveis, e é recusado antes
de rodar se tiver comandos que executam código ou mudam a sintaxe
(#eval, run_cmd, IO, unsafe, @[extern], macro, notation, …). Isto é um
protótipo: para código de terceiros hostis, rode o Lean num contêiner e
confira o termo exportado com lean4checker.
"""

from __future__ import annotations

import hashlib
import importlib.resources
import json
import os
import re
import shutil
import subprocess
import tempfile
from datetime import datetime, timezone
from pathlib import Path

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN = [
    (r"\bsorry\b", "usa sorry"),
    (r"\badmit\b", "usa admit"),
    (r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", "declara axioma novo"),
    (r"\bnative_decide\b", "usa native_decide (confia no compilador, não no kernel)"),
    (r"\bunsafe\b", "usa código unsafe"),
    (r"(?m)^\s*#", "comandos # não são permitidos na submissão (#eval, #print, #exit…)"),
    (r"\b(?:run_cmd|run_elab|run_meta|run_tac)\b", "executa código durante a checagem"),
    (r"\bIO\b", "usa IO (efeitos colaterais)"),
    (r"@\[\s*(?:extern|implemented_by|init)", "usa atributo de código nativo"),
    (r"\b(?:initialize|builtin_initialize)\b", "usa initialize"),
    (r"(?m)^\s*(?:import|prelude)\b", "import é definido pela afirmação, não pela submissão"),
    (r"(?m)^\s*(?:local\s+|scoped\s+)?(?:macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix)\b",
     "altera a sintaxe da linguagem"),
    (r"(?m)^\s*(?:namespace|section|end)\b", "abre ou fecha escopos (namespace/section/end)"),
]


def prelude_text(name: str) -> str:
    """Lê um prelúdio confiável empacotado (funciona também dentro do mvei.pyz)."""
    return importlib.resources.files("mvei").joinpath("lean", name).read_text(encoding="utf-8")


def find_lean() -> str | None:
    return shutil.which("lean")


def find_lake() -> str | None:
    return shutil.which("lake")


def lean_version(lean: str | None = None) -> str:
    lean = lean or find_lean()
    if not lean:
        return "indisponível"
    try:
        out = subprocess.run([lean, "--version"], capture_output=True, text=True, timeout=30).stdout
    except (OSError, subprocess.SubprocessError):
        return "indisponível"
    m = re.search(r"version ([^,\s]+)", out)
    return m.group(1) if m else out.strip()[:40]


def screen(source: str) -> list[str]:
    """Motivos para recusar a submissão antes de rodar qualquer coisa."""
    return [why for pat, why in FORBIDDEN if re.search(pat, source)]


def strip_comments(text: str) -> str:
    """Troca comentários Lean (-- e /- -/, aninhados) por espaços, preservando linhas."""
    out, i, depth, n = [], 0, 0, len(text)
    in_str = False
    while i < n:
        c, nxt = text[i], text[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_str and c == '"':
            in_str = True
        elif in_str:  # conteúdo de string vira espaço (não é código)
            if c == "\\":
                out.append("  " if nxt != "\n" else " \n")
                i += 2
                continue
            if c == '"':
                in_str = False
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
                continue
        elif c == "/" and nxt == "-":
            depth += 1
            out.append("  ")
            i += 2
            continue
        elif depth and c == "-" and nxt == "/":
            depth -= 1
            out.append("  ")
            i += 2
            continue
        elif depth == 0 and c == "-" and nxt == "-":
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        out.append(c if (depth == 0 or c == "\n") else " ")
        i += 1
    return "".join(out)


def audit_source(text: str) -> list[tuple[int, str, str]]:
    """Auditoria estática de um arquivo Lean qualquer (ex.: dos seus repositórios).

    Não substitui o kernel: aponta onde há sorry, admit, axiomas novos e
    native_decide, que são o que impede um arquivo de valer como prova fechada.
    Comentários são ignorados.
    """
    checks = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*axiom\s+\S+", "axioma declarado"),
        (r"\bnative_decide\b", "native_decide"),
    ]
    original = text.splitlines()
    found = []
    for n, code in enumerate(strip_comments(text).splitlines(), 1):
        for pat, label in checks:
            if re.search(pat, code):
                found.append((n, label, original[n - 1].strip()[:120]))
    return found


def _build(formal: dict, source: str, theorem: str, polarity: bool) -> tuple[str, int]:
    parts = [f"import {m}" for m in formal.get("imports", [])]
    if formal.get("prelude"):
        parts.append(prelude_text(formal["prelude"]))
    stmt = formal["statement"] if polarity else f"¬ ({formal['statement']})"
    parts += ["", "-- ===== submissão =====", source.rstrip(), "",
              "-- ===== verificação MVEI =====",
              f"example : {stmt} := @{theorem}"]
    text = "\n".join(parts) + "\n"
    print_line = text.count("\n") + 1
    text += f"#print axioms {theorem}\n"
    return text, print_line


def check(claim: str, formal: dict | None, source: str, theorem: str, polarity: bool = True,
          lake_dir: str | Path | None = None, timeout: int = 120, memory_mb: int = 4096) -> dict:
    """Checa a submissão e devolve um certificado (accepted True/False com motivos)."""
    cert = dict(
        claim=claim, theorem=theorem, polarity=polarity, accepted=False, reasons=[],
        axioms=None, statement=None, lean_version=None,
        source_sha256=hashlib.sha256(source.encode("utf-8")).hexdigest(),
        checked_at=datetime.now(timezone.utc).isoformat(timespec="seconds"),
        engine="mvei",
    )
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.']*", theorem or ""):
        cert["reasons"].append("nome de teorema inválido")
        return cert
    if not formal or not formal.get("statement"):
        cert["reasons"].append("esta afirmação não tem enunciado formal registrado; só pode ser assumida")
        return cert
    cert["statement"] = formal["statement"] if polarity else f"¬ ({formal['statement']})"
    bad = screen(source)
    if bad:
        cert["reasons"] += bad
        return cert
    needs_mathlib = bool(formal.get("imports"))
    if needs_mathlib and not lake_dir:
        cert["reasons"].append("o enunciado usa " + ", ".join(formal["imports"]) +
                               "; rode com --lake-dir apontando para um projeto Lean que tenha essa biblioteca")
        return cert
    lean = find_lean()
    if lake_dir:
        lake = find_lake()
        if not lake:
            cert["reasons"].append("lake não encontrado no PATH")
            return cert
        cmd_prefix, cwd = [lake, "env", "lean"], str(lake_dir)
    else:
        if not lean:
            cert["reasons"].append("Lean não encontrado no PATH (instale com elan: https://lean-lang.org)")
            return cert
        cmd_prefix, cwd = [lean], None
    cert["lean_version"] = lean_version(lean)

    text, print_line = _build(formal, source, theorem, polarity)
    with tempfile.TemporaryDirectory(prefix="mvei-gate-") as tmp:
        path = Path(tmp) / "Submission.lean"
        path.write_text(text, encoding="utf-8")
        env = {"PATH": os.environ.get("PATH", ""), "HOME": tmp, "LANG": "C.UTF-8",
               # o elan procura os toolchains em $HOME/.elan; como HOME é isolado, aponta explicitamente
               "ELAN_HOME": os.environ.get("ELAN_HOME") or str(Path.home() / ".elan")}
        for k in ("LEAN_PATH", "SYSTEMROOT", "USERPROFILE", "APPDATA", "LOCALAPPDATA", "TEMP", "TMP"):
            if k in os.environ:
                env[k] = os.environ[k]
        cmd = cmd_prefix + ["--json", f"-M{memory_mb}", str(path)]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout,
                                  cwd=cwd or tmp, env=env)
        except subprocess.TimeoutExpired:
            cert["reasons"].append(f"tempo esgotado ({timeout}s)")
            return cert
        except OSError as e:
            cert["reasons"].append(f"não foi possível rodar o Lean: {e}")
            return cert

    msgs = []
    for line in proc.stdout.splitlines():
        try:
            msgs.append(json.loads(line))
        except ValueError:
            continue
    errors = [m for m in msgs if m.get("severity") == "error"]
    sorries = [m for m in msgs if m.get("kind") == "hasSorry" or "declaration uses 'sorry'" in m.get("data", "")]
    if errors:
        first = errors[0]
        text_ = " ".join(first.get("data", "").split())
        cert["reasons"].append(f"erro do Lean (linha {first.get('pos', {}).get('line')}): {text_[:300]}")
    if sorries:
        cert["reasons"].append("o Lean relatou uso de sorry")
    if proc.returncode != 0 and not errors:
        cert["reasons"].append(f"o Lean terminou com código {proc.returncode}: {proc.stderr.strip()[:200]}")

    axiom_msg = next((m["data"] for m in msgs
                      if m.get("pos", {}).get("line") == print_line and m.get("severity") == "information"), None)
    if axiom_msg is not None:
        if "does not depend on any axioms" in axiom_msg:
            cert["axioms"] = []
        else:
            m = re.search(r"depends on axioms: \[(.*)\]", axiom_msg, re.S)
            cert["axioms"] = [a.strip() for a in m.group(1).split(",")] if m else None
    if cert["axioms"] is None:
        if not errors:
            cert["reasons"].append("não foi possível ler a lista de axiomas")
    else:
        extra = sorted(set(cert["axioms"]) - STANDARD_AXIOMS)
        if extra:
            cert["reasons"].append("depende de axiomas fora do padrão: " + ", ".join(extra))

    cert["accepted"] = not cert["reasons"]
    return cert
