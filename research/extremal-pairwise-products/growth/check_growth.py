"""Check the finite arithmetic and the stable eight-coordinate witness."""
from fractions import Fraction
from itertools import combinations_with_replacement

EXAMPLE = (318,186,148,127,122,118,115,109)
OFFSETS = (133,66,37,18,13,9,6,0)


def extend(top, bottom, steps):
    for _ in range(steps):
        top = top*top // bottom + 1
    return top


def small_case(steps, source_bottom, cap):
    assert extend(source_bottom, source_bottom, steps+7) == cap
    triples = 0
    for h in range(1,cap+1):
        span_cap = (cap-h+1)//(2**steps)-1
        for F in range(2, 3*(span_cap-31)//34+1):
            for G in range(1,F):
                triples += 1
                g, f = h+G, h+F
                e = max(f*f//g, g*g//h)+1
                d = e*e//f+1
                if d*h >= f*f:
                    continue
                c = d*d//h+1
                b = c*c//f+1
                a = b*b//h+1
                assert extend(a,h,steps) > cap
    return triples


def main():
    pairs = tuple(combinations_with_replacement(range(8),2))
    stable = sorted(pairs, key=lambda ij:
                    (OFFSETS[ij[0]]+OFFSETS[ij[1]], OFFSETS[ij[0]]*OFFSETS[ij[1]]))
    products = [EXAMPLE[i]*EXAMPLE[j] for i,j in pairs]
    assert len(set(products)) == 36
    assert len({(OFFSETS[i]+OFFSETS[j], OFFSETS[i]*OFFSETS[j]) for i,j in pairs}) == 36
    assert stable == sorted(pairs, key=lambda ij: EXAMPLE[ij[0]]*EXAMPLE[ij[1]])
    assert 133*Fraction(16,15)**15 > 128*Fraction(68,25)
    for k,(bottom,cap) in enumerate(((114,307),(243,636),(482,1312),(997,2659))):
        print(k+8, cap, small_case(k,bottom,cap))


if __name__=="__main__":
    main()
