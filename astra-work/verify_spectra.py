"""Finite certificates and arithmetic checks. Python >= 3.9, standard library.
Run without -O. All tests are deterministic and use exact integer arithmetic.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O so the certificates are checked.")

def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))

def factors(n):
    assert n > 0
    d = 2
    while d*d <= n:
        while n % d == 0:
            yield d
            n //= d
        d += 1
    if n > 1:
        yield n

def sf(n):
    assert n != 0
    return (1 if n > 0 else -1)*prod(p for p, k in
            Counter(factors(abs(n))).items() if k % 2)

def delta(p,q):
    return (p*q)**2 - 400*p - 4*q

def negative():
    W = defaultdict(list)
    for p in range(2, 102):
        for q in range(2, 201//p + 1):
            t = delta(p,q)
            if t < 0 and prime(p) and prime(q):
                W[sf(-t)].append((p,q))
    return dict(W)

@lru_cache(None)
def norm801(D):
    """Return (is 801 represented by U^2-D V^2, number of states tested).
    No reliance on a cutoff for U or V. The loop terminates by repetition.
    """
    s = isqrt(D)
    assert s*s < D
    m, d = 0, 1
    A, H, C = 1, s, s*s-D
    seen = set()
    while True:
        t = (m,d,A,H,C)
        if t in seen:
            return False, len(seen)
        seen.add(t)
        a = (s + m)//d
        m = a*d - m
        assert (D - m*m) % d == 0
        d = (D - m*m)//d
        b = (s + m)//d
        A,H,C = C,H+b*C,A+2*b*H+b*b*C
        assert A and H*H-A*C == D
        for n in range(2 + 801//(2*s)):
            r = 801*A + D*n*n
            if r < 0:
                continue
            h = isqrt(r)
            if h*h != r:
                continue
            for sign in (-1,1):
                if (sign*h - H*n) % A == 0:
                    u = (sign*h - H*n)//A
                    assert A*u*u + 2*H*n*u + C*n*n == 801
                    return True, len(seen)

BASE = [293,229,653,1133,1541,197,2333,2213,1973,1661,
        155,787,1787,427,3323,1283,571,4211]
MARK = [293,229,653,103,23,197,2333,2213,1973,151,
        31,787,1787,7,3323,1283,571,4211]
TRIPLE = [1131,1595,4043]
FREE = [995,269,2371]
GEN = BASE + TRIPLE + FREE

def bitvector(a):
    assert a > 0 and a == sf(a)
    return 1 + sum(1 << p for p in factors(a))  # sign bit for -a

def span_check(W):
    pivots = {}
    def reduce_row(x):
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        return x
    for a in GEN:
        x = reduce_row(bitvector(a))
        assert x
        pivots[x.bit_length()] = x
    assert {a for a in W if not reduce_row(bitvector(a))} == set(GEN)
    assert all((-a)%8 in (3,5) for a in GEN)
    assert Counter(len(W[a]) for a in GEN) == {1:19,2:4,3:1}
    totals = {0}
    for a in GEN:
        totals |= {v + len(W[a]) for v in totals}
    assert totals == set(range(31))
    for a,p in zip(BASE,MARK):
        assert prime(p) and pow(801,(p-1)//2,p) == p-1
        assert [x for x in GEN if x%p == 0] == [a]
    for p, inc in [(13,[1131,4043]), (29,[1131,1595])]:
        assert pow(801,(p-1)//2,p) == p-1
        assert [x for x in GEN if x%p == 0] == inc
    short, markers = BASE+[1595,4043,995], MARK+[29,13,199]
    assert all([x for x in short if x%p==0]==[a] for p,a in zip(markers,short))
    assert max(sum(a%p==0 for p in markers) for a in W)==2
    assert Counter(len(W[a]) for a in short)=={1:17,2:3,3:1}
    b = sf(prod(TRIPLE))
    assert b == 51315
    L = FREE + [b]
    expected = iter([(267655,29), (2359145,295), (2042337,175),
                     (637799,93), (13803735,143), (121667865,1493),
                     (1302600496263,19113)])
    for t in (2,4):
        for I in combinations(L,t):
            D = sf(prod(I))
            yes,steps = norm801(D)
            print("exceptional D and visited states:",D,steps)
            assert not yes and (D,steps)==next(expected)

def graph_check(W):
    def blocked(a):
        return any(p > 2 and pow(801,(p-1)//2,p)==p-1 for p in factors(a))
    V = sorted(a for a in W if not blocked(a))
    assert len(V) == 22 and sum(len(W[a]) for a in W if blocked(a)) == 25
    E = {(a,b) for a,b in combinations(V,2)
         if not norm801(a*b//gcd(a,b)**2)[0]}
    for size, count, weight in [(1,22,2),(2,50,4),(3,20,5),(4,0,0)]:
        cliques = [t for t in combinations(V,size)
                   if all(e in E for e in combinations(t,2))]
        top = max((sum(len(W[a]) for a in t) for t in cliques), default=0)
        print("size, cliques, maximum weight:",size,len(cliques),top)
        assert (len(cliques),top) == (count,weight)

def prime_terms():
    proven = set()
    rows = [(241425398315657, 5, [2]*3 + [17,37,1601,29967533]),
            (6386243820984721, 13, [2]*4 + [3]*3 + [5,7,11,1153,33302107]),
            (868529159653922057, 3, [2]*3 + [17,6386243820984721])]
    for m,g,F in rows:
        assert prod(F) == m-1
        assert all(x in proven or prime(x) for x in set(F))
        assert pow(g,m-1,m)==1 and all(pow(g,(m-1)//x,m)!=1 for x in set(F))
        proven.add(m)
    q = {0:17,1:425}
    for n in range(0,10):
        q[n+2] = 34*q[n+1]-q[n]-16
    for n in range(0,-9,-1):
        q[n-1] = 34*q[n]-q[n+1]-16
    assert q[-1]==137 and q[11]==rows[2][0] and q[-9]==rows[0][0]
    assert all(q[i]%5==(2,0,2)[i%3] and q[i]%17==(0,0,1,1)[i%4] for i in q)
    assert q[2]==13*1109
    for i,x in q.items():
        v = isqrt(delta(2,x)//2)
        assert delta(2,x)==2*v*v and v%12==0
    print("Both large prime terms certified.")

def examples():
    for p,q,D,y in [(2,17,2,12),(2,137,2,192),(2,425,2,600),
                    (77,14,7,402),(3,29,37,13),(23,47,37,177),
                    (1,23,37,1),(2,3,-194,2),(3,11,-155,1),
                    (5,5,-155,3),(11,5,-155,3),(2,5,-5,12),
                    (2,11,-10,6),(7,7,-427,1)]:
        assert delta(p,q) == D*y*y
    for l in [3,5,7,11,13,17,19,23,29,31,37,101]:
        good = any(delta(p,q)%l==0 for p in range(1,l) for q in range(1,l))
        assert good == (l != 7)
    assert prime(821) and 23**3+10000 == 27*821
    a,b = 1,0
    for i in range(24):
        a,b = 73*a + 444*b, 12*a + 73*b
    assert a%529 == 1 and b%23 == 0 and a*a-37*b*b == 1
    U,V = 329,23
    for n in range(8):
        p,r = divmod(U+200,529)
        assert r == 0 and V%23 == 0 and delta(p,23) == 37*(V//23)**2
        U,V = U*a + 37*V*b, U*b + V*a
    assert all(delta(p,q)!=0 for p in range(2,102) for q in range(2,202//p+1))
    for D in (2,3,5,7,13,37):
        assert all((p*p*q-2)**2-D*(p*y)**2 == 400*p**3+4
                   +p*p*(delta(p,q)-D*y*y)
                   for p,q,y in [(2,17,12),(7,3,2),(77,14,402)])

if __name__ == "__main__":
    W = negative()
    assert len(W)==43 and sum(map(len,W.values()))==52
    assert Counter(map(len,W.values())) == {1:35,2:7,3:1}
    for w in (1,2,3):
        print("weight",w,sorted(a for a in W if len(W[a])==w))
    span_check(W)
    graph_check(W)
    prime_terms()
    examples()
    print("Certificates checked.")
