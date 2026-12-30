#!/usr/bin/env python3
"""Exact minimum generator sets of an explicitly supplied finite Horn system.

A seed is one existing listed atom, never an arbitrarily created conjunction.
This checks finite derivability only, not independence in mathematics. A graph
extracted from Lean source text still needs typed proof replay.

Usage: python3 minimo_gerador_horn.py HORN.json CERTIFICATE.json
"""
import hashlib
import itertools
import json
import sys
from collections import defaultdict, deque
from pathlib import Path


def closed_set(facts, rules, seeds=()):
    """Least Horn model containing facts and seeds, with provenance."""
    have = {x: {"kind": "fact"} for x in facts}
    for x in seeds:
        have.setdefault(x, {"kind": "seed"})
    index = defaultdict(list)
    remaining = []
    for i, r in enumerate(rules):
        prem = set(r["premises"])
        remaining.append(len(prem))
        for p in prem:
            index[p].append(i)
    queue = deque(have)
    for i, r in enumerate(rules):
        if remaining[i] == 0 and r["conclusion"] not in have:
            have[r["conclusion"]] = {"kind": "rule", "index": i}
            queue.append(r["conclusion"])
    while queue:
        p = queue.popleft()
        for i in index.get(p, ()):
            remaining[i] -= 1
            c = rules[i]["conclusion"]
            if remaining[i] == 0 and c not in have:
                have[c] = {"kind": "rule", "index": i}
                queue.append(c)
    return have


def verify_model(facts, rules, seeds, model):
    """Every positive fact and seed is present; every rule is satisfied."""
    return (set(facts) | set(seeds)) <= model and all(
        not set(r["premises"]) <= model or r["conclusion"] in model
        for r in rules
    )


def proof_trace(targets, closure, rules):
    visited = set()
    trace = []
    def visit(x):
        if x in visited:
            return
        visited.add(x)
        w = closure[x]
        if w["kind"] == "rule":
            r = rules[w["index"]]
            for p in r["premises"]:
                visit(p)
            trace.append({"atom": x, "kind": "rule", "index": w["index"],
                          "premises": r["premises"], "reference": r["reference"]})
        else:
            trace.append({"atom": x, "kind": w["kind"]})
    for t in sorted(targets):
        visit(t)
    return trace


def minimum(facts, rules, candidates, targets):
    candidates = sorted(set(candidates))
    targets = set(targets)
    all_model = closed_set(facts, rules, candidates)
    if not targets <= all_model.keys():
        return {"status": "UNREACHABLE", "missing": sorted(targets - all_model.keys())}
    # If even all other candidates fail, this seed is mandatory.
    # The closed valuation is a countermodel for derivability without it.
    mandatory = []
    necessity = []
    for a in candidates:
        other = [b for b in candidates if b != a]
        c = closed_set(facts, rules, other)
        miss = sorted(targets - c.keys())
        if miss:
            assert verify_model(facts, rules, other, set(c))
            mandatory.append(a)
            necessity.append({"seed": a, "missing_targets": miss,
                              "model_sha256": hashlib.sha256(
                                  json.dumps(sorted(c), ensure_ascii=False).encode()).hexdigest(),
                              "model_size": len(c)})
    optional = [a for a in candidates if a not in mandatory]
    tested = 0
    rejected_by_size = {}
    winners = []
    for size in range(len(optional) + 1):
        reject = 0
        for subset in itertools.combinations(optional, size):
            tested += 1
            seed = sorted(mandatory + list(subset))
            c = closed_set(facts, rules, seed)
            if targets <= c.keys():
                assert verify_model(facts, rules, seed, set(c))
                winners.append(seed)
            else:
                reject += 1
        rejected_by_size[str(len(mandatory) + size)] = reject
        if winners:
            break
    assert winners
    witness = winners[0]
    closure = closed_set(facts, rules, witness)
    assert targets <= closure.keys()
    return {"status": "EXACT_FINITE_MINIMUM", "minimum": len(witness),
            "mandatory": mandatory, "necessity": necessity,
            "candidate_count": len(candidates), "optional_count": len(optional),
            "subsets_tested_after_necessity": tested,
            "rejected_by_size": rejected_by_size, "minimum_sets": winners,
            "sufficiency_trace": proof_trace(targets, closure, rules)}


def main():
    src, dest = map(Path, sys.argv[1:3])
    raw = src.read_bytes()
    x = json.loads(raw)
    fam = [f for f in x["families"] if f["situacao"].startswith("RESIDUAL")]
    by_atom = defaultdict(list)
    for f in fam:
        by_atom[f["no"]].append(f["id"])
    result = minimum(x["facts"], x["rules"], by_atom, by_atom)
    result.update({"schema": "mcore.finite-horn.minimum.v1",
                   "scope": "Minimum relative to this exact extracted Horn graph and listed residual atoms. Not a lower bound in mathematics or kernel type certification. Model and proof obligations in legacy source-level graph are not interchangeable.",
                   "input_sha256": hashlib.sha256(raw).hexdigest(),
                   "stats": x["stats"], "unary_basis": x["unary_basis"],
                   "atom_labels": by_atom})
    dest.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({k: result.get(k) for k in ["status", "minimum", "candidate_count", "optional_count", "subsets_tested_after_necessity", "rejected_by_size"]}))
    print("minimum generators:", [[by_atom[a] for a in s] for s in result.get("minimum_sets", [])])


if __name__ == "__main__":
    main()
