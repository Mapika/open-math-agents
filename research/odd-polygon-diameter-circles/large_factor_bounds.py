"""Check the coefficient counts, integral bounds and size of the universal order."""
from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt, prod
from support_bound import residual

def main():
    coefficients=Counter(residual().values())
    assert coefficients=={-48:1,-16:6,-8:6,-4:24,-2:168,-1:192,1:48,2:120,4:60,6:8,10:24}
    # Twice the bonus assigned to each term. A singleton must pay four and a double two.
    bonus={-2:4,-8:2,-4:1,2:1,-1:1}
    for a,b in combinations_with_replacement(coefficients,2):
        if a+b==-2 or a==b==2:
            assert bonus.get(a,0)+bonus.get(b,0)>=2
    assert sum(coefficients[c]*w for c,w in bonus.items())==1020
    assert sum(coefficients[c] for c in coefficients if c%2)==240
    assert isqrt(11*40**2*2//6)==76
    assert isqrt(10*40**4//6)==2065
    primes=[p for p in range(3,390,2) if all(p%d for d in range(2,isqrt(p)+1))]
    universal=1
    for p in primes:
        power=p
        while power*p<=2065:
            power*=p
        universal*=p*power
    assert len(primes)==76 and len(str(universal))==338
    print('Squarefree odd product M has', len(str(prod(primes))), 'digits.')
    print('Universal polygon order has',len(str(universal)),'digits.')
    print('Some counterexample, if one exists, has order at most',2065*prod(primes))

if __name__=='__main__':
    main()
