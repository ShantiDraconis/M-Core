"""Authenticated checkpoint recovery with optional trusted external anchor.
Without an anchor use full replay, retaining detection of prefix tampering.
"""
import hashlib,hmac,json
from enforce import require,POLICY,TERMINAL

def recover(store,anchor=None):
    db=store.db; db.execute('BEGIN')
    try:
        if anchor is None:
            rows,seq,head=store.replay()
            result=(rows,seq,head,0)
        else:
            # Anchor must come from independent trusted storage, not this database.
            n,head=anchor
            require(type(n) is int and n>=0)
            rows={}; seq=0; prev=''
            if n:
                for idx,body,mac in db.execute('SELECT seq,body,mac FROM checkpoints WHERE seq<=? ORDER BY seq DESC',(n,)):
                    if idx!=n or not hmac.compare_digest(mac,store.mac('A02',body)): continue
                    c=json.loads(body)
                    if c['seq']!=idx or c['policy']!=POLICY or c['head']!=head: continue
                    event=db.execute('SELECT body,mac FROM events WHERE seq=?',(idx,)).fetchone()
                    require(event and hashlib.sha256(event[0]).hexdigest()==head and hmac.compare_digest(event[1],store.mac('A01',event[0])))
                    rows={k:tuple(v) for k,v in c['rows'].items()}; seq=idx; prev=head; break
            start=seq
            for idx,body,mac in db.execute('SELECT seq,body,mac FROM events WHERE seq>? ORDER BY seq',(seq,)):
                require(idx==seq+1 and hmac.compare_digest(mac,store.mac('A01',body)))
                e=json.loads(body); require(e['prev']==prev and e['policy']==POLICY)
                old,rev=rows.get(e['id'],('UNEXPLORED',0)); require(e['revision']==rev and e['from']==old)
                rows[e['id']]=(e['to'],rev+1); seq=idx; prev=hashlib.sha256(body).hexdigest()
                if seq==n: require(prev==head)
            require(seq>=n and (n!=0 or head==''))
            result=(rows,seq,prev,start)
        rows,seq,head,start=result
        return {k:('QUARANTINED' if v[0] in TERMINAL else v[0],v[1]) for k,v in rows.items()},seq,head,start
    finally: db.rollback()
