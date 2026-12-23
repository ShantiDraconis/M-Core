import sqlite3, json, hashlib
from contextlib import closing

def enqueue(path, task):
    payload=json.dumps(task,sort_keys=True,separators=(',',':'))
    key=hashlib.sha256(payload.encode()).hexdigest()
    with closing(sqlite3.connect(path)) as db, db:
        db.execute('CREATE TABLE IF NOT EXISTS queue (hash TEXT PRIMARY KEY, payload TEXT NOT NULL, state TEXT NOT NULL)')
        db.execute('INSERT OR IGNORE INTO queue VALUES (?,?,?)',(key,payload,'QUEUED'))
    return key

if __name__=='__main__':
    import tempfile, pathlib
    with tempfile.TemporaryDirectory() as d:
        p=pathlib.Path(d)/'queue.db'
        k=enqueue(p,{'id':'a'}); assert enqueue(p,{'id':'a'})==k
        with closing(sqlite3.connect(p)) as db:
            assert db.execute('SELECT count(*) FROM queue').fetchone()[0]==1
            try:
                with db:
                    db.execute('UPDATE queue SET state=?',('RUNNING',)); raise RuntimeError()
            except RuntimeError: pass
        with closing(sqlite3.connect(p)) as db:
            assert db.execute('SELECT state FROM queue').fetchone()[0]=='QUEUED'
        assert enqueue(p,{'id':'b'})!=k
        with closing(sqlite3.connect(p)) as db:
            assert db.execute('SELECT count(*) FROM queue').fetchone()[0]==2
    print('5 assertions PASS')
