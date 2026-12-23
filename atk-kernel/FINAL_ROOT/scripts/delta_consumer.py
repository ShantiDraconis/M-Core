import sqlite3, json, hashlib, time, uuid
from contextlib import contextmanager
from graphlib import TopologicalSorter

@contextmanager
def transaction(path):
    db=sqlite3.connect(path,timeout=30,isolation_level=None)
    try:
        db.execute('BEGIN IMMEDIATE')
        db.execute('CREATE TABLE IF NOT EXISTS jobs (id TEXT PRIMARY KEY, hash TEXT NOT NULL, payload TEXT NOT NULL, state TEXT NOT NULL, token TEXT, expires REAL)')
        yield db
        db.commit()
    except BaseException:
        db.rollback(); raise
    finally: db.close()

def sync(path, queue, checkpoint):
    if (checkpoint.get('deployment'),checkpoint.get('sha')) != (queue['activeDeployment'],queue['activeSHA']): raise ValueError('snapshot mismatch')
    if checkpoint.get('state')!='SAFE_CHECKPOINT': return 0
    tasks=queue['tasks']; graph={t['id']:set(t.get('depends_on',[])) for t in tasks}
    if len(graph)!=len(tasks) or any(d not in graph for ds in graph.values() for d in ds): raise ValueError('invalid dependencies')
    list(TopologicalSorter(graph).static_order())
    with transaction(path) as db:
        for t in tasks:
            if t['state']!='QUEUED': continue
            payload=json.dumps(t,sort_keys=True,separators=(',',':')); h=hashlib.sha256(payload.encode()).hexdigest()
            old=db.execute('SELECT hash FROM jobs WHERE id=?',(t['id'],)).fetchone()
            if old and old[0]!=h: raise ValueError('changed task requires new revision id')
            db.execute('INSERT OR IGNORE INTO jobs VALUES (?,?,?,?,NULL,NULL)',(t['id'],h,payload,'QUEUED'))
        return db.execute('SELECT count(*) FROM jobs').fetchone()[0]

def claim(path, lease=300):
    if lease<=0: raise ValueError('invalid lease')
    with transaction(path) as db:
        # Expired jobs require reconciliation, not automatic duplicate execution.
        db.execute("UPDATE jobs SET state='QUARANTINED' WHERE state='RUNNING' AND expires<=?",(time.time(),))
        done={r[0] for r in db.execute("SELECT id FROM jobs WHERE state='DONE'")}
        for i,p in db.execute("SELECT id,payload FROM jobs WHERE state='QUEUED' ORDER BY id"):
            if not set(json.loads(p).get('depends_on',[]))<=done: continue
            token=uuid.uuid4().hex
            db.execute("UPDATE jobs SET state='RUNNING',token=?,expires=? WHERE id=?",(token,time.time()+lease,i))
            return i,token
    return None

def finish(path,i,token):
    with transaction(path) as db:
        return db.execute("UPDATE jobs SET state='DONE' WHERE id=? AND token=? AND state='RUNNING' AND expires>?",(i,token,time.time())).rowcount==1
