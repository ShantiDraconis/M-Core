"""Reduce decoded ASCII digit chunks in order. No credentials or network access."""
import hashlib
import json
import sys

def census(paths):
    counts = [0]*10
    n = 0
    last = None
    files = []
    for path in paths:
        h = hashlib.sha256()
        start = n
        with open(path, "rb") as f:
            while chunk := f.read(1024*1024):
                h.update(chunk)
                if any(b < 48 or b > 57 for b in chunk):
                    raise ValueError("Expected decoded ASCII digits only")
                if n == 0 and chunk[0] != 51:
                    raise ValueError("Expected initial 3")
                z = chunk.rfind(b"0")
                if z >= 0:
                    prefix = chunk[:z+1]
                    last = {"index": n+z, "counts": [counts[k]+prefix.count(bytes([48+k])) for k in range(10)]}
                for k in range(10):
                    counts[k] += chunk.count(bytes([48+k]))
                n += len(chunk)
        files.append({"path":path,"start":start,"end_exclusive":n,"sha256":h.hexdigest()})
    assert sum(counts)==n
    if last:
        assert sum(last["counts"])==last["index"]+1
    return {"processed":n,"counts":counts,"last_zero":last,"files":files,"source_verified":False}

if __name__ == "__main__":
    print(json.dumps(census(sys.argv[1:]),indent=2))
