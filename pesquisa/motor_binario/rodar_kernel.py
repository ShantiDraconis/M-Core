#!/usr/bin/env python3
"""Gera um arquivo Lean por alvo (motor + linha de base, mesmo orçamento) e julga pelo kernel.

Critério de aceite de um candidato (o 𝒱):
  1. o Lean elabora o candidato sem erro (sem sorryAx no termo);
  2. os axiomas do termo estão em {propext, Classical.choice, Quot.sound};
  3. o termo não usa o próprio alvo nem uma declaração de enunciado idêntico (vazamento).
"""
import json, os, subprocess, sys, concurrent.futures as cf, time, hashlib

OUT = sys.argv[2]
os.makedirs(OUT, exist_ok=True)
jobs = json.load(open(sys.argv[1]))
NPAR = int(sys.argv[3]) if len(sys.argv) > 3 else 3
HB = 100000

STD = '#[`propext, `Classical.choice, `Quot.sound]'


def lean_file_p1(job):
    lines = [f"import {m}" for m in job["imports"]]
    lines += ["import Mathlib.Tactic", "set_option linter.all false", "set_option autoImplicit false", ""]
    spans = []
    for i, c in enumerate(job["cands"]):
        a = len(lines) + 1
        lines.append(f"set_option maxHeartbeats {HB} in")
        lines.append(f"example : {job['goal_lean']} := {c['tac']}")
        spans.append((a, len(lines)))
        lines.append("")
    return "\n".join(lines) + "\n", spans


def lean_file(job, idxs):
    lines = [f"import {m}" for m in job["imports"]]
    lines += ["import Mathlib.Tactic", "set_option linter.all false", "set_option autoImplicit false", ""]
    names = []
    for i, c in enumerate(job["cands"]):
        if i not in idxs:
            continue
        nm = f"MotorCand.c{i}"
        names.append(nm)
        lines.append(f"set_option maxHeartbeats {HB} in")
        lines.append(f"theorem {nm} : {job['goal_lean']} := {c['tac']}")
        lines.append("")
    leak = ", ".join(f"`{x}" for x in job["leak"]) or ""
    for nm in names:
        lines.append(f"#print axioms {nm}")
    lines.append("open Lean Meta Elab Command in")
    lines.append("run_cmd do")
    lines.append("  let env ← getEnv")
    lines.append(f"  let std : Array Name := {STD}")
    lines.append(f"  let leak : Array Name := #[{leak}]")
    lines.append(f"  for nm in #[{', '.join('`' + n for n in names)}] do")
    lines.append("    match env.find? nm with")
    lines.append("    | none => IO.println s!\"RES {nm} AUSENTE\"")
    lines.append("    | some ci =>")
    lines.append("      let axs ← liftCoreM (Lean.collectAxioms nm)")
    lines.append("      let bad := axs.filter (fun a => !std.contains a)")
    lines.append("      let mut used : Array Name := #[]")
    lines.append("      let mut todo : Array Name := #[nm]")
    lines.append("      let mut vis : NameSet := {}")
    lines.append("      while h : todo.size > 0 do")
    lines.append("        let x := todo.back")
    lines.append("        todo := todo.pop")
    lines.append("        if vis.contains x then continue")
    lines.append("        vis := vis.insert x")
    lines.append("        match env.find? x with")
    lines.append("        | some c2 =>")
    lines.append("          for u in (match c2 with | .thmInfo v => v.value.getUsedConstants | .defnInfo v => v.value.getUsedConstants | _ => #[]) do")
    lines.append("            used := used.push u")
    lines.append("            if (`MotorCand).isPrefixOf u then todo := todo.push u")
    lines.append("        | none => pure ()")
    lines.append("      let lk := used.filter (fun u => leak.contains u)")
    lines.append("      IO.println s!\"RES {nm} AX={bad} LEAK={lk}\"")
    return "\n".join(lines) + "\n"


def lean_run(fn, timeout):
    try:
        r = subprocess.run(["lean", fn], capture_output=True, text=True, timeout=timeout, cwd="/home/claude/m-core/atk-kernel")
        return r.stdout + r.stderr, False
    except subprocess.TimeoutExpired as e:
        o = e.stdout or b""
        return (o.decode(errors="replace") if isinstance(o, bytes) else o), True


def run(job):
    import re
    base = os.path.join(OUT, job["id"].replace("/", "_"))
    t = time.time()
    src, spans = lean_file_p1(job)
    open(base + ".p1.lean", "w").write(src)
    out1, to1 = lean_run(base + ".p1.lean", job.get("timeout", 1500))
    open(base + ".p1.out", "w").write(out1)
    errlines = {int(m.group(1)) for m in re.finditer(r"\.p1\.lean:(\d+):\d+: error", out1)}
    last = max([int(m.group(1)) for m in re.finditer(r"\.p1\.lean:(\d+):\d+:", out1)] or [0])
    surv = []
    for i, (a, b) in enumerate(spans):
        if any(a <= L <= b for L in errlines):
            job["cands"][i]["veredito"] = "rejeitado_elaboracao"
        elif to1 and a > last:
            job["cands"][i]["veredito"] = "timeout"
        else:
            surv.append(i)
    job["sobreviventes_p1"] = surv
    if surv:
        fn = base + ".p2.lean"
        open(fn, "w").write(lean_file(job, set(surv)))
        out, to = lean_run(fn, job.get("timeout", 1500))
        open(base + ".p2.out", "w").write(out)
        import re as _re
        axd = {}
        for m in _re.finditer(r"'(MotorCand\.c\d+)' depends on axioms: \[([^\]]*)\]", out):
            axd[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
        for m in _re.finditer(r"'(MotorCand\.c\d+)' does not depend on any axioms", out):
            axd[m.group(1)] = []
        STDS = {"propext", "Classical.choice", "Quot.sound"}
        res = {}
        for line in out.splitlines():
            if line.startswith("RES "):
                p = line.split(); nm = p[1]
                if p[2] == "AUSENTE":
                    res[nm] = "ausente"
                else:
                    lk = line.split("LEAK=")[1]
                    axs = axd.get(nm)
                    bad = None if axs is None else [a for a in axs if a not in STDS]
                    if lk != "#[]":
                        res[nm] = "vazamento"
                    elif bad is None:
                        res[nm] = "sem_auditoria_axiomas"
                    elif bad:
                        res[nm] = "rejeitado_axiomas:" + ",".join(bad)
                    else:
                        res[nm] = "aceito"
                    job["cands"][int(nm.split("c")[-1])]["axiomas"] = axs
        for i in surv:
            job["cands"][i]["veredito"] = res.get(f"MotorCand.c{i}", "timeout" if to else "sem_resultado")
    job["segundos"] = round(time.time() - t, 1)
    job["timeout_arquivo"] = to1
    return job


def run_old(job):
    fn = os.path.join(OUT, job["id"].replace("/", "_") + ".lean")
    open(fn, "w").write(lean_file(job, set(range(len(job["cands"])))))
    t = time.time()
    try:
        r = subprocess.run(["lean", fn], capture_output=True, text=True, timeout=job.get("timeout", 1500),
                           cwd="/home/claude/m-core/atk-kernel")
        out = r.stdout + r.stderr
        to = False
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        to = True
    open(fn[:-5] + ".out", "w").write(out)
    res = {}
    for line in out.splitlines():
        if line.startswith("RES "):
            p = line.split()
            nm = p[1]
            if p[2] == "AUSENTE":
                res[nm] = "ausente"
            else:
                ax = line.split("AX=")[1].split(" LEAK=")[0]
                lk = line.split("LEAK=")[1]
                res[nm] = "aceito" if ax == "#[]" and lk == "#[]" else ("vazamento" if lk != "#[]" else "rejeitado:" + ax)
    for i, c in enumerate(job["cands"]):
        c["veredito"] = res.get(f"MotorCand.c{i}", "timeout" if to else "sem_resultado")
    job["segundos"] = round(time.time() - t, 1)
    job["timeout_arquivo"] = to
    return job


done = []
with cf.ThreadPoolExecutor(NPAR) as ex:
    for j in ex.map(run, jobs):
        a = sum(c["veredito"] == "aceito" for c in j["cands"] if c["origem"].startswith("motor"))
        b = sum(c["veredito"] == "aceito" for c in j["cands"] if c["origem"] == "base")
        print(j["id"], "motor", a, "base", b, j["segundos"], "TO" if j["timeout_arquivo"] else "", flush=True)
        done.append(j)
        json.dump(done, open(os.path.join(OUT, "resultados.json"), "w"), ensure_ascii=False, indent=0)
