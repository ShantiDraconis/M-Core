from .operator_genesis import compose
def intertwines(T,A,B):
    return compose(T,A)==compose(B,T)
