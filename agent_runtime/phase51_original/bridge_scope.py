"""A29 scope registry prototype. No proof or certificate verification yet."""
from enforce import canonical, require
import hashlib
PROBLEMS=('RH','NS','YM','HODGE','BSD','P_NP','POINCARE','BEAL','MCNF')
def scope_digest(scope): return hashlib.sha256(canonical(scope)).hexdigest()
def closure(scope, verified=None):
    # Until A09/A10 are integrated, no external certificate is trusted.
    require(verified is None)
    require(set(scope)=={'math','bridge'})
    require(all(isinstance(scope[k],list) and scope[k] and all(isinstance(x,str) and x for x in scope[k]) and len(set(scope[k]))==len(scope[k]) for k in scope))
    return {'OPEN_MATH':True,'CLOSED_MATH':False,'OPEN_BRIDGE':True,'CLOSED_BRIDGE':False,'scope_hash':scope_digest(scope)}
