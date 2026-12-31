from concurrent.futures import ThreadPoolExecutor
from .discovery import prioritize
def parallel_routes(graph,queries,workers=4):
    # Independent finite proof path and model checks; compare results before publication.
    with ThreadPoolExecutor(max_workers=workers) as pool:
        work=[(a,b,pool.submit(graph.path,a,b),pool.submit(graph.separating_valuation,a,b)) for a,b in queries]
        out=[]
        for a,b,fp,fv in work:
            p=fp.result();v=fv.result()
            if (p is None)==(v is None):raise RuntimeError("inconsistent search")
            out.append({"source":a,"target":b,"path":None if p is None else [e.__dict__ for e in p],"valuation":v})
    return out
