from .theorem_genesis import synthesize_transport
def construct(graph,source,target,imports):
    if graph.path(source,target) is None:return None
    return synthesize_transport(graph,source,target,imports)
