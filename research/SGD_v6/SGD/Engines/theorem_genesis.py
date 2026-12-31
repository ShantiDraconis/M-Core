from itertools import permutations
from .discovery import emit_lean
from .scheduler import parallel_routes
def discover_all_directed(graph):
    return parallel_routes(graph,list(permutations(sorted(graph.nodes),2)))
def synthesize_transport(graph,start,end,imports):
    return emit_lean(graph,start,end,imports)
