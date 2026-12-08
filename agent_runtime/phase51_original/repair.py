"""A03/A04: conservative diagnostic and bounded repair routing; never certifies."""
import hashlib, re, sqlite3
from enforce import require

def diagnose(log, returncode):
    require(isinstance(log,str) and type(returncode) is int and returncode != 0)
    rules = [('ENVIRONMENT', r'missing manifest|toolchain|lake update|no space left|connection.*(?:reset|lost)|timed out'), ('CONTAMINATION', r'\bsorry\b|\badmit\b|contaminated|circular dependency'), ('PROOF_GAP', r'unsolved goals|tactic.*failed|declaration has metavariables'), ('FORMALIZATION', r'unknown identifier|type mismatch|unexpected token|failed to synthesize')]
    hits=[kind for kind,pattern in rules if re.search(pattern,log,re.I)]
    kind='CONTAMINATION' if 'CONTAMINATION' in hits else hits[0] if len(hits)==1 else 'UNKNOWN'
    return {'kind':kind,'log_hash':hashlib.sha256(log.encode()).hexdigest(),'returncode':returncode}

class RepairRouter:
    def __init__(self,path,limit=3):
        require(type(limit) is int and limit>0)
        self.limit=limit; self.db=sqlite3.connect(path,isolation_level=None)
        self.db.execute('CREATE TABLE IF NOT EXISTS attempts(oid TEXT, route TEXT, digest TEXT, PRIMARY KEY(oid,route,digest))')
    def route(self,oid,route,log,returncode):
        require(bool(oid) and bool(route)); d=diagnose(log,returncode)
        action={'ENVIRONMENT':'REPAIR_ENVIRONMENT','FORMALIZATION':'FORMALIZER','PROOF_GAP':'PRODUCER','CONTAMINATION':'QUARANTINE_REQUEST','UNKNOWN':'MANUAL_REVIEW'}[d['kind']]
        if action in ('QUARANTINE_REQUEST','MANUAL_REVIEW'): return dict(d,action=action)
        self.db.execute('BEGIN IMMEDIATE')
        try:
            count=self.db.execute('SELECT count(*) FROM attempts WHERE oid=? AND route=?',(oid,route)).fetchone()[0]
            seen=self.db.execute('SELECT 1 FROM attempts WHERE oid=? AND route=? AND digest=?',(oid,route,d['log_hash'])).fetchone()
            if count>=self.limit or seen: action='FINAL_ROOT_REVIEW'
            else: self.db.execute('INSERT INTO attempts VALUES(?,?,?)',(oid,route,d['log_hash']))
            self.db.commit()
        except BaseException: self.db.rollback(); raise
        return dict(d,action=action)
