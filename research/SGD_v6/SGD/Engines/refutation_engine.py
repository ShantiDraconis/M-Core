from .logic_genesis import truth_models
from .residual_engine import residual_vector
def graph_countermodel(graph,source,target):
    return graph.separating_valuation(source,target)
def finite_identity_counterexample(f,g,points):
    for x in points:
        a,b=f(x),g(x)
        if a!=b:return {"input":x,"left":a,"right":b,"scope":"exact finite-domain counterexample"}
    return None
