"""Eliminate all two-variable factorial moments from the order-82 residual.

Requires SymPy. Run python bulk.py operator82.json [--output DIRECTORY].
Outputs are rational ONE-FORMS: take the q-residue, with no extra 1/q factor.
"""
import argparse
import json
from hashlib import sha256
from math import comb
from pathlib import Path

from sympy import QQ
from sympy.polys.fields import field
from connection import K, q, s, x, ts, marks, connection, parity

U, v = field("v", QQ)


def reciprocal(poly):
    degree = poly.degree(q.numer)
    reversed_poly = {(degree-i,j):c for (i,j),c in poly.items()}
    return K.new(K.ring.from_dict(reversed_poly))/q**degree


def inverse_q(value):
    return reciprocal(value.numer)/reciprocal(value.denom) if value else K.zero


def laurent(value):
    """Split a Laurent polynomial in q into coefficients in Q(s)."""
    if not value:
        return {}
    denominator_degrees = {i for i,j in value.denom}
    assert len(denominator_degrees) == 1
    shift, = denominator_degrees
    den = U.ring.from_dict({(j,):a for (i,j),a in value.denom.items()})
    by_power = {}
    for (i,j),a in value.numer.items():
        by_power.setdefault(i-shift,{})[(j,)] = a
    return {i:U.new(U.ring.from_dict(a),den) for i,a in by_power.items()}


def assemble(coeffs):
    if not coeffs:
        return K.zero
    common = U.ring.one
    for a in coeffs.values():
        common = common.lcm(a.denom)
    shift = min(0,min(coeffs))
    out = {}
    for i,a in coeffs.items():
        numerator = a.numer*common.exquo(a.denom)
        out.update({(i-shift,j):c for (j,),c in numerator.items()})
    den = {(-shift,j):a for (j,),a in common.items()}
    return K.new(K.ring.from_dict(out), K.ring.from_dict(den))


def twisted_primitive(h,rhs):
    """Find z Laurent with z' - h'z = rhs by canceling leading q powers."""
    residual = laurent(rhs)
    hp = laurent(h.diff(q))
    coeffs = {}
    lo = min(residual)-min(hp)
    while residual and max(residual)-max(hp) >= lo:
        i = max(residual)-max(hp)
        c = -residual[max(residual)]/hp[max(hp)]
        coeffs[i] = c
        for j,a in hp.items():
            residual[i+j] = residual.get(i+j,U.zero)+a*c
        residual[i-1] = residual.get(i-1,U.zero)-i*c
        residual = {k:a for k,a in residual.items() if a}
    assert not residual
    z = assemble(coeffs)
    assert not (z.diff(q)-h.diff(q)*z-rhs)
    return z


def eliminate(operators):
    assert len(operators) == 83 and max(map(len,operators)) == 6
    matrices = [connection(v) for v in (q,s)]
    inputs = [parity(e) for e in range(2)]
    L = [sum(s**(82-j)*c*comb(d,k)*(-j)**(d-k)
             for j,row in enumerate(operators) for d,c in enumerate(row) if d>=k)
         for k in range(6)]
    vec = [a+s*b/(q*q) for a,b in zip(*inputs)]
    euler = [vec]
    for _ in range(5):
        vec = [s*(vec[j].diff(s)+sum(vec[k]*row[j] for k,row in enumerate(matrices[1])
                                      if vec[k] and row[j]))
               for j in range(11)]
        euler.append(vec)
    raw = [sum(L[k]*euler[k][j] for k in range(6))/q for j in range(11)]

    # q inversion swaps the two original position paths. The normalized marks
    # scale by x^3, the Gaussian by x^2, and the original-variable edges permute.
    twins = [0,1,2,7,8,9,6,3,4,5,10]
    certs = []
    boundary = []
    for i in range(11):
        scale = (x**3 if i<2 else x**2 if i==2 else 1)
        rhs = (raw[i]+scale*inverse_q(raw[twins[i]])/q**2)/2
        for k,c in enumerate(certs):
            if matrices[0][k][i]:
                rhs -= c*matrices[0][k][i]
        if i >= 3:
            boundary.append(rhs)
            continue

        gauge = (q if i == 2 else 1)/(x*(x-1))
        if i < 2:
            point = marks[i]
        else:
            point = -ts[2][(1,)]/(2*ts[2][(2,)])
        action = ts[i](point)
        diagonal = matrices[0][i][i]
        assert not (diagonal-gauge.diff(q)/gauge+action.diff(q))
        c = twisted_primitive(action,gauge*rhs)/gauge
        assert not (c.diff(q)+diagonal*c-rhs)
        certs.append(c)
    return certs,boundary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('operator',type=Path)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    if args.output:
        args.output.mkdir(parents=True,exist_ok=True)
    certs,edges = eliminate(json.loads(args.operator.read_text()))
    for name,value in [*[(f'bulkcert{i}',v) for i,v in enumerate(certs)],
                       *[(f'bulkedge{i}',v) for i,v in enumerate(edges,3)]]:
        data = str(value).encode()
        print(name,sha256(data).hexdigest())
        if args.output:
            (args.output/name).write_bytes(data)
