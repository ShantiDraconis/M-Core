import json, pathlib, re, subprocess, sys
P=pathlib.Path
allow={"propext","Classical.choice","Quot.sound"}
names=("riemannHypothesis","riemannZeta_eq_zero_re","LFunction_ne_zero_of_half_lt_re","LFunction_eq_zero_re","LFunction_eq_zero_re_of_isPrimitive")
if len(sys.argv)>1:
    txt=P(sys.argv[1]).read_text()
    for name in names:
        m=re.search(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",txt)
        if not m:
            assert f"'{name}' does not depend on any axioms" in txt, name
        else:
            assert {a.strip() for a in m[1].split(",") if a.strip()} <= allow, name
    print("GRH_AXIOM_ALLOWLIST_PASS")
else:
    import tomllib
    root=P("/home/lean/mathlib")
    assert P("lean-toolchain").read_text().strip()==root.joinpath("lean-toolchain").read_text().strip()=="leanprover/lean4:v4.35.0"
    pin="56a005855ea17e0b0958f73ec801ae140b0a1679"
    packages={p["name"]:p for p in json.loads(P("lake-manifest.json").read_text())["packages"]}
    mathlib={p["name"]:p for p in json.loads(root.joinpath("lake-manifest.json").read_text())["packages"]}
    assert set(packages)==set(mathlib)|{"mathlib"}
    assert packages["mathlib"]["rev"]==pin
    assert next(p for p in tomllib.loads(P("lakefile.toml").read_text())["require"] if p["name"]=="mathlib")["rev"]==pin
    def head(path): return subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()
    assert head(root)==pin
    for n,p in mathlib.items():
        assert packages[n]["rev"]==p["rev"]==head(root/".lake/packages"/n),n
    print("GRH_DEPENDENCY_PINS_VERIFIED")
