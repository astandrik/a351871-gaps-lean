"""Local verification for Theorem 5. Only the Python 3 standard library is needed.

This is a finite cross-check, not an input to Lean. For every tested divisor it
builds a terminal pair modulo each required prime power, then independently
reverses the entire word and checks the content at every step.
"""
from itertools import combinations
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run without -O")


def prime_powers(n):
    assert n > 0
    q, out = 2, {}
    while q*q <= n:
        while n % q == 0:
            out[q] = out.get(q, 1)*q
            n //= q
        q += 1 if q == 2 else 2
    if n > 1:
        out[n] = n
    return out


def divisors(n):
    ds = [1]
    for p, power in prime_powers(n).items():
        old = ds.copy()
        while power > 1:
            ds.extend(x*power for x in old)
            power //= p
    return ds


def thresholds():
    offsets = [(0, 0)]
    limits = {}
    banned = 2
    for s in range(1, 101):
        a,b = offsets[-1]
        u,v = b-a-1,a
        offsets.append((u,v))
        banned *= gcd(u,v)
        if s >= 3:
            d = abs(u)
            while (shared := gcd(banned,d)) > 1:
                d //= shared
            limits[s] = d
    return offsets,limits


OFFSETS, DELTA = thresholds()
PRIMES = [n for n in range(2,204) if all(n%q for q in range(2,isqrt(n)+1))]


def accepts(p, prime_power, labels, terminal):
    """Check all inverse steps at p^(1+max v_p(g)), following note 2392298."""
    m = p*prime_power**2
    x,y = (a%m for a in terminal)
    if p == 2 and (x%2 == 0 or y%2 == 0):
        return False
    for g in reversed(labels):
        x,y = (g*(y-g)-x)%m,x
        if gcd(m,gcd(x,y)) != gcd(m,g):
            return False
    return True


def witness(p, power, d, s, t):
    M = d*d
    if power > 1:
        x,y = M, OFFSETS[t][1]+d
    elif p == 5 and M%5 == 4:
        x,y = 1,0
    elif p in (2,3,5):
        x,y = -1,-1
    else:
        x = -1

        def good(y):
            c = M*(y-M)+1
            if (y+1)**2%p in (1,p-1) or (c+1)**2%p in (1,p-1):
                return False
            a,b = c,x
            for _ in range(s):
                a,b = b-a-1,a
            return a%p != 0 or (b-d)%p != 0

        y = next(z for z in range(p) if good(z))
    for _ in range(t):
        x,y = y,x+y+1
    if power > 1:
        assert x%d == y%d == 0
        quotient = (x+y)//d
    else:
        quotient = (x+y)*pow(d,-1,p) % p
    return y,d+quotient


def word(s,t,d):
    return [d]+[1]*s+[d*d]+[1]*t+[d]


def local_checks(s,t,d):
    labels = word(s,t,d)
    primes = {p:1 for p in PRIMES if p <= len(labels)}
    primes.update(prime_powers(d))
    for p,power in primes.items():
        last = witness(p,power,d,s,t)
        assert accepts(p,power,labels,last), (s,t,d,p)
    return len(primes)


def replay(x,y,s,t,d):
    assert x>0 and y>0 and x%2 == y%2 == 1
    for g in word(s,t,d):
        assert gcd(x,y) == g
        x,y = y,g+(x+y)//g


def main():
    overlap = ordered = local = 0
    for s,t in combinations(DELTA,2):
        limit = gcd(DELTA[s],DELTA[t])
        if limit == 1:
            continue
        overlap += 1
        for d in divisors(limit):
            if d == 1:
                continue
            for a,b in [(s,t),(t,s)]:
                ordered += 1
                local += local_checks(a,b,d)
    assert (overlap,ordered,local) == (21,50,1302)
    print("Distinct lengths through 100:",overlap,"pairs,",ordered,
          "ordered triples,",local,"prime-power checks")
    # Include the diagonal and the exceptional common prime at length seven.
    diagonal = [local_checks(s,s,d) for s in range(3,28) for d in divisors(DELTA[s]) if d>1]
    print("Equal lengths through 27:",len(diagonal),"triples,",sum(diagonal),"prime-power checks")
    for args in [(124163,6617,17,27,13),(9989,3227,11,15,7),
                 (235,3305,13,19,5),(1915,1415,19,13,5)]:
        replay(*args)
    bad = [5]+[1]*13+[5]+[1]*19+[5]
    assert not any(accepts(3,1,bad,(i,j)) for i in range(3) for j in range(3))
    assert accepts(3,1,word(13,19,5),(2,1))
    print("PASS: four complete integer trajectories and the obstruction at 3.")


if __name__ == "__main__":
    main()
