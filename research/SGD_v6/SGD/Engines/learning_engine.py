"""Keep investigative observations separate from locally replayed proofs."""
from pathlib import Path
import json
from .certification import axiom_audit_ok,sha256
def integrate_generated_certificate(result,knowledge_path,investigative_path):
    path=Path(investigative_path)
    evidence=Path(knowledge_path).parent
    mod=result.get("module","")
    if mod and mod.replace("_","").isalnum():
        try:
            artifact=evidence/(mod+".olean");source=evidence/(mod+".lean");log=evidence/(mod+".compile.log");check=evidence/(mod+".checker.log")
            cert=json.loads((evidence/(mod+".certificate.json")).read_text())
            if (result.get("status")=="KERNEL_OK_GENERATED_TRANSPORT" and result.get("compile_exit")==0 and result.get("leanchecker_exit")==0 and result.get("axiom_audit_pass") is True and result.get("terminal_discharge") is False and
                all(result.get(k)==cert.get(k) for k in ("source_sha256","artifact_sha256","compile_log_sha256","checker_log_sha256","declaration","status")) and
                result.get("source_sha256")==sha256(source) and result.get("artifact_sha256")==sha256(artifact) and result.get("compile_log_sha256")==sha256(log) and result.get("checker_log_sha256")==sha256(check) and
                axiom_audit_ok(log.read_text(),result["declaration"])):
                path=Path(knowledge_path)
        except (ValueError,OSError,KeyError):pass
    path.parent.mkdir(parents=True,exist_ok=True)
    existing=[json.loads(x) for x in path.read_text().splitlines()] if path.exists() else []
    if any(x.get("source_sha256")==result.get("source_sha256") and x.get("status")==result.get("status") for x in existing):return False
    with path.open("a") as f:f.write(json.dumps(result,sort_keys=True)+"\n")
    return True

# Operational learning augments the existing knowledge gate. None of these
# classifications constitutes a formal proof or a mathematical refutation.
_OBSTRUCTION_KIND={
    'TIMEOUT':'OPERATIONAL_LIMIT',
    'COMPILATION_ERROR':'FORMALIZATION_OR_TOOLCHAIN_BLOCKER',
    'PROOF_SEARCH_EXHAUSTED':'STRATEGY_EXHAUSTED_NOT_FALSE',
    'SEPARATING_FINITE_MODEL':'PREMISE_INSUFFICIENCY_CANDIDATE',
    'FREE_PARAMETER':'PARAMETER_UNDERDETERMINATION',
    'REFUTATION_CANDIDATE':'COUNTEREXAMPLE_PENDING_TYPE_CORRESPONDENCE',
    'FOUNDATION_LIMIT':'FOUNDATION_LIMIT_INVESTIGATIVE',
    'FIDELITY_MISSING':'CORRESPONDENCE_OBSTRUCTION',
}
_REPAIR={
    'OPERATIONAL_LIMIT':'REUSE_CACHE_OR_INDEPENDENT_ROUTE',
    'FORMALIZATION_OR_TOOLCHAIN_BLOCKER':'ISOLATE_EXACT_DEFINITION_AND_REPLAY_CONSUMER',
    'STRATEGY_EXHAUSTED_NOT_FALSE':'EXPLORE_INDEPENDENT_PRODUCER',
    'PREMISE_INSUFFICIENCY_CANDIDATE':'FIND_INDEPENDENT_INVARIANT_EXCLUDING_MODEL',
    'PARAMETER_UNDERDETERMINATION':'PRESERVE_FREE_DOMAIN_AND_FIND_INDEPENDENT_CONSTRAINT',
    'COUNTEREXAMPLE_PENDING_TYPE_CORRESPONDENCE':'CHECK_ORIGINAL_DOMAIN_AND_TRANSPORT_REFUTATION',
    'FOUNDATION_LIMIT_INVESTIGATIVE':'TEST_MODEL_AND_STRENGTHEN_ONLY_WITH_PROVED_CORRESPONDENCE',
    'CORRESPONDENCE_OBSTRUCTION':'PRODUCE_FAITHFUL_MAP_AND_REPLAY_ORIGINAL_CONSUMER',
}

def record_obstruction(path,*,target,route,fingerprint,outcome,evidence,scope):
    """Record one reproducible failure. Target, route and dependency pin are
    part of deduplication; never convert a failed search into proof of negation.
    A separate already-existing kernel certificate gate admits proven results.
    """
    import re,hashlib
    if not all(isinstance(x,str) and x for x in (target,route,scope)) or not re.fullmatch(r'[0-9a-f]{64}',fingerprint):
        raise ValueError('invalid typed attempt scope or dependency fingerprint')
    if outcome not in _OBSTRUCTION_KIND:raise ValueError('unknown obstruction outcome')
    evidence=Path(evidence)
    if not evidence.is_file():raise ValueError('actual evidence file is required')
    kind=_OBSTRUCTION_KIND[outcome]
    rec={'target':target,'route':route,'fingerprint':fingerprint,'outcome':outcome,'kind':kind,
         'scope':scope,'evidence_name':evidence.name,'evidence_sha256':sha256(evidence),
         'new_formulation':_REPAIR[kind],'mathematical_refutation':False,'terminal_discharge':False,
         'state':'INVESTIGATIVE_OBSTRUCTION_NOT_CERTIFIED_THEOREM'}
    rec['attempt_id']=hashlib.sha256(json.dumps(rec,sort_keys=True).encode()).hexdigest()
    p=Path(path);p.parent.mkdir(parents=True,exist_ok=True)
    previous=[json.loads(x) for x in p.read_text().splitlines()] if p.exists() else []
    if rec['attempt_id'] not in {x.get('attempt_id') for x in previous}:
        with p.open('a') as f:f.write(json.dumps(rec,sort_keys=True)+'\n')
    return rec

def next_independent_route(path,target,fingerprint,routes):
    """Skip any route with >=2 distinct failed attempts at the same pin.
    A changed dependency fingerprint allows replay. Exhaustion returns None,
    which is a scheduling boundary and never a mathematical conclusion.
    """
    p=Path(path);data=[json.loads(x) for x in p.read_text().splitlines()] if p.exists() else []
    failures={r:set() for r in routes}
    for x in data:
        if x.get('target')==target and x.get('fingerprint')==fingerprint and x.get('route') in failures:
            failures[x['route']].add(x['attempt_id'])
    return next((r for r in routes if len(failures[r])<2),None)
