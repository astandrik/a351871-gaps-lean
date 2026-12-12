"""A351871. Check local words [h,1^s,j] and the two-rank formula.
Python 3.10+, no dependencies, no network. Run with assertions enabled.
"""
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def primes(n):
    return [p for p in range(2, n+1) if all(p % q for q in range(2,isqrt(p)+1))]


@lru_cache(None)
def prime_powers(a):
    out = {}
    for p in primes(isqrt(a)):
        if a % p:
            continue
        q = 1
        while a % p == 0:
            a //= p
            q *= p
        out[p] = q
    if a > 1:
        out[a] = a
    return out


@lru_cache(None)
def backward(s):
    # Q^{-s}(1,1) - (1,1), in raw coordinates.
    x,y = 0,0
    for _ in range(s):
        x,y = y-x-1,x
    return x,y


@lru_cache(None)
def pisano(p):
    x,y = 1,1
    for k in range(1,p*p+1):
        x,y = y,(x+y)%p
        if x == y == 1:
            return k
    raise AssertionError(p)


def criterion(h,s,j):
    assert h>1 and j>1 and h%2==j%2==1 and s>0
    a,b = backward(s)
    if a%gcd(h,j):
        return "common_divisor"
    if any(pisano(p)<=s for p in prime_powers(j)):
        return "early_hit"
    if gcd(j,a,b-h)>1:
        return "prior_gcd"
    if h%3==0 and j%3!=0 and s>=7:
        return "start_mod_3"
    return "possible"


def crt(rows):
    a,m = 0,1
    for x,n in rows:
        a += m*((x-a)*pow(m,-1,n)%n)
        m *= n
    return a,m


def labels(x,y,s):
    assert x>0 and y>0 and x%2==y%2==1
    out=[]
    for _ in range(s+2):
        g = gcd(x,y)
        out.append(g)
        x,y = y,g+(x+y)//g
    return out


def witness(h,s,j):
    # Construct one actual trajectory. Small primes are handled by CRT.
    # Testing consecutive lifts avoids factoring the remaining large numbers.
    a,b = backward(s)
    pp = prime_powers(j)
    ks,ys = [],[]
    for p in sorted(set(primes(s+2)) | set(pp) | set(prime_powers(h))):
        if p in pp:
            q = pp[p]
            g = gcd(h,q)
            assert a%g == 0
            k0 = (a//g)*pow(h//g,-1,q//g)%(q//g) if g<q else 0
            ks.append((k0,q))
            ys.append((b+q,p*q))
        elif h%p==0:
            ks.append((1,p))
            ys.append((1 if p==3 else 2,p))
        else:
            ks.append((-pow(h,-1,p),p))
            ys.append((-1,p))
    k,mk = crt(ks)
    y0,my = crt(ys)
    limit = max(abs(backward(t)[0]) for t in range(s+1))
    k += max(0,(limit//h-k)//mk+1)*mk
    x = h*k
    assert x>limit
    y0 += max(0,(h+k-y0)//my+1)*my
    for t in range(1000):
        y = y0+t*my
        A = h*(y-h)-x
        if labels(A,x,s)==[h]+[1]*s+[j]:
            return A,x,t
    raise AssertionError(("witness not found",h,s,j))


@lru_cache(None)
def fib(n):
    if n<2:
        return n
    return fib(n-1)+fib(n-2)


def strip(n,z):
    while (d:=gcd(n,z))>1:
        n//=d
    return n


def rank(period):
    assert period>0 and period%2==0
    if period%4==2:
        return period
    return period//4 if period%8==4 else period//2


def primitive(n):
    w = fib(n)
    for d in range(1,n):
        if n%d==0:
            w = strip(w,fib(d))
    return w


def ranks(s):
    z1,z2=rank(s+1),rank(2*(s-3))
    return z1,z2,strip(primitive(z1)*primitive(z2),6)


def original_limit(s):
    # Strip primes with an early Fibonacci return.
    n = abs(backward(s)[0])
    assert n==fib(s-1)+1
    for t in range(1,s+1):
        n = strip(n,gcd(fib(t),fib(t+1)-1))
    return n


def word_at_prime(h, s, j, p):
    """mrkombat #2392298: test backward from the terminal pair, using no gap formula."""
    hp=prime_powers(h).get(p,1)
    jp=prime_powers(j).get(p,1)
    m=p*max(hp,jp)
    # The first coordinate at the last inverse step must be a multiple of jp.
    for y0 in range(0,m,jp):
        for z0 in range(m):
            if p==2 and (y0%2==0 or z0%2==0):
                continue
            if y0%(p*jp)==0 and (z0-j)%p==0:
                continue
            y,z=(j*(z0-j)-y0)%m,y0
            for _ in range(s):
                if y%p==0 and (z-1)%p==0:
                    break
                y,z=(z-1-y)%m,y
            else:
                if y%hp==0 and (y%(p*hp)!=0 or (z-h)%p!=0):
                    return True
    return False


def main():
    totals={}
    witnesses=sha256()
    for s in range(1,32):
        for h,j in product(range(3,42,2),repeat=2):
            reason=criterion(h,s,j)
            ps=sorted(set(primes(s+2)) | set(prime_powers(h)) | set(prime_powers(j)))
            passed=all(word_at_prime(h,s,j,p) for p in ps)
            assert passed==(reason=="possible"), (h,s,j,reason)
            totals[reason]=totals.get(reason,0)+1
            if passed:
                A,x,_=witness(h,s,j)
                assert labels(A,x,s)==[h]+[1]*s+[j]
                witnesses.update(f"{h},{s},{j},{A},{x}\n".encode())
    assert totals==dict(possible=4418,common_divisor=1941,early_hit=4506,
                         prior_gcd=153,start_mod_3=1382)
    assert witnesses.hexdigest()=="84e5215cb7c3f691d4819e0af502d1062388b8d68cf8a653fb60d1778efdad71"
    print("GCD words compared:",sum(totals.values()),"  First rejection or success:",totals)
    print("Replayed witness stream SHA256:",witnesses.hexdigest())
    for s in range(9,200,2):
        assert ranks(s)[2]==original_limit(s)
    for x,y,s,d in [(12035,725,13,145),(594785,1175,19,235),(3121261,299,27,299)]:
        assert labels(x,y,s)==[d]+[1]*s+[d] and ranks(s)[2]==d
    assert labels(845,143,9)==[13]+[1]*9+[11]
    assert criterion(23,9,11)=="prior_gcd"
    assert criterion(3,7,11)=="start_mod_3"
    for x,y,h,s,j,t,d in [(1127,35,7,11,7,15,7),(4277,287,7,15,7,11,7),
                          (235,3305,5,13,25,19,5),(1915,1415,5,19,25,13,5)]:
        assert labels(x,y,s+t+1)==[h]+[1]*s+[j]+[1]*t+[d]
    print("PASS: 96 rank products and all explicit controls.")


if __name__=="__main__":
    main()
