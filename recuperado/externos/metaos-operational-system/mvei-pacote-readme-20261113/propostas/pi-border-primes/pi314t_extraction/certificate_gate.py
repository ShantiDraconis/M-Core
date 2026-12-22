#!/usr/bin/env python3
"""Create/verify small immutable stage certificates.

A stage certificate records evidence references and refuses GREEN unless every
required check is true. It does not infer scientific truth from empirical data.
"""
from __future__ import annotations
import argparse, hashlib, json
from pathlib import Path

REQUIRED={
 "K0":["manifest_schema","object_count","manifest_hash"],
 "K1":["source_pinned"],
 "K2":["worker_exit_zero","byte_count"],
 "K3":["object_schema","object_hash","local_invariants"],
 "K4":["all_expected_objects","no_duplicates","no_unknown_objects"],
 "K5":["manifest_order","merge_hash"],
 "K6":["fractional_total","integer_total","count_sum"],
 "K7":["independent_recheck"],
 "K8":["upstream_green","release_hash"],
}

def certify(stage:str,checks:dict,evidence:list[str])->dict:
    required=REQUIRED[stage]
    missing=[x for x in required if checks.get(x) is not True]
    core={"schema":"pi314t-stage-certificate-v1","stage":stage,"required":required,
          "checks":checks,"evidence":sorted(evidence),"missing":missing,
          "status":"GREEN" if not missing else "RED"}
    core["certificate_sha256"]=hashlib.sha256(json.dumps(core,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    return core

def main():
    p=argparse.ArgumentParser(); p.add_argument("stage",choices=sorted(REQUIRED)); p.add_argument("checks_json"); p.add_argument("--evidence",action="append",default=[]); p.add_argument("--output",required=True); a=p.parse_args()
    checks=json.loads(Path(a.checks_json).read_text()); result=certify(a.stage,checks,a.evidence)
    Path(a.output).write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    raise SystemExit(0 if result["status"]=="GREEN" else 2)
if __name__=="__main__": main()
