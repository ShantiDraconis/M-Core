"""Adapters for the deterministic frontier agents; no terminal promotion."""
import json
from pathlib import Path
from fractions import Fraction
import importlib.util

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("frontier_exact", HERE / "frontier_exact.py")
F = importlib.util.module_from_spec(spec)
spec.loader.exec_module(F)

def execute(historical, root):
    raw = F.run()
    gates = json.loads((Path(root)/"scripts/terminal_gates.json").read_text(encoding="utf-8"))["lines"]
    raw["A37"] = {**historical, "current_terminal_targets": [{
        "line": l["id"], "producer": l["producer"], "statement": l["statement_root"],
        "bridges": l["bridges"], "obligations": l["obligations"],
        "link": l.get("linking"), "equivalence": l.get("producer_equivalence")
    } for l in gates], "scope": "historical syntax extraction and current manifest comparison; not proof dependency audit"}
    bounds = []
    for r in raw["A42"]["witnesses"]:
        u = Fraction(r["upper_exact"])
        for b in [Fraction(1),Fraction(1,2),Fraction(3,8),Fraction(1,3),Fraction(8,25)]:
            if u < b:
                bounds.append({"N":r["N"],"strict_upper":str(b),"proof_scope":"DN(N)<=residualSq<=U<b; by monotonicity also for all M>=N","source":"ATK.RiemannConcrete.DN_le_residualSq and DN_antitone"})
    raw["A41"] = {"RH_transfers":bounds,"Beal_conditional_transfers":raw["A38"]["conditional_example"]["trace"],"scope":"rational comparison with analytical enclosure; Beal transfers are conditional; Lean not run"}
    return raw
