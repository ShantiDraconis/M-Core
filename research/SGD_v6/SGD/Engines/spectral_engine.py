from .number_genesis import exact_fraction as F
from .residual_engine import squared_energy
def finite_measure(weights):
    """Support lower edge of a finite, nonnegative atomic rational measure."""
    pairs=tuple((F(l),F(w)) for l,w in weights)
    if any(l<0 or w<0 for l,w in pairs):raise ValueError("positive spectral measure required")
    support=tuple((l,w) for l,w in pairs if w>0)
    return {"mass":sum((w for l,w in support),F(0)),"support_inf":min((l for l,w in support),default=None),"support":support,"scope":"finite atomic measure, empty support separately represented"}
