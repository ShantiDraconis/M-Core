from pathlib import Path
import yaml, hashlib, json, hmac
ROOT=Path(__file__).parent/'governance'
P=yaml.safe_load((ROOT/'STATE_TRANSITIONS.yaml').read_text())
A=yaml.safe_load((ROOT/'AGENT_AUTHORITY.yaml').read_text())
POLICY=hashlib.sha256(b''.join(p.read_bytes() for p in sorted(ROOT.iterdir()))).hexdigest()
TERMINAL={'GREEN','DISPROVED','IMPOSSIBLE_PROVEN','INDEPENDENT'}
GATES={f'G{i:02}' for i in range(1,10)}
def require(x):
    if not x: raise PermissionError('default deny')
def canonical(x): return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
class Engine:
    # In-memory reference implementation; keys must be provisioned externally in production.
    def __init__(self,keys): self.keys=keys; self.rows={}; self.revoked=set()
    def verify(self,role,payload,signature):
        require(role in self.keys and hmac.compare_digest(hmac.new(self.keys[role],canonical(payload),'sha256').hexdigest(),signature))
    def commit(self,role,request,signature,certificate=None):
        self.verify(role,request,signature); require('commit_state' in A['roles'].get(role,[]))
        oid=request['id']; old,rev=self.rows.get(oid,('UNEXPLORED',0)); new=request['to']
        require(request['revision']==rev and request['policy']==POLICY)
        guard=P['transitions'].get(old,{}).get(new)
        for g in P['global_transitions']:
            if old in g['from'] and new==g['to']: guard=g['guard']
        require(guard and new not in P['explicitly_forbidden'].get(old,[]))
        if new in TERMINAL:
            require(certificate is not None)
            c,s=certificate; self.verify('A06',c,s)
            require(c['request']==request and c['outcome']==new and c['manifest'] and c['manifest'] not in self.revoked)
            require(set(c['gates'])==GATES and all(v is True for v in c['gates'].values()))
            require(c['claim_hash'] and c['dependency_valid'] is True and c['acyclic'] is True and c['extra_hypotheses']==[])
        else:
            # Nonterminal guards are deliberately not implemented; deny rather than bypass.
            raise PermissionError('nonterminal guard enforcement pending')
        self.rows[oid]=(new,rev+1)
