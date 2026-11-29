"""Propagate the A261280 certificate to the absolute constant for A139383."""
from fractions import Fraction as Q

from verify import exp_bounds

elo, ehi = exp_bounds(Q(1))
assert Q("2.8654079") < Q("7.7889863") / ehi
assert Q("7.7889865") / elo < Q("2.8654081")
print("2.8654079 < c/e < 2.8654081")
