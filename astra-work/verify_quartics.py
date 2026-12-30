"""Reproduce the two quartic counts in Appendix A. Python 3.9 or later."""
if not __debug__:
    raise RuntimeError("Run without -O to retain the arithmetic checks.")

from array import array
from math import gcd, isqrt

def count(B):
    limit = 7*B
    sf = array("L", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        q = p*p
        for j in range(q, limit + 1, q):
            while sf[j] % q == 0:
                sf[j] //= q
    def key(a, b, c):
        return tuple(sorted((sf[a], sf[b], sf[c])))

    first, second = set(), set()
    n1 = n2 = 0
    for u in range(2, isqrt(B) + 1):
        for v in range(1, u):
            if (u-v) % 2 == 0 or gcd(u, v) != 1:
                continue
            if u*u + v*v <= B:
                first.add(key(u*u-v*v, 2*u*v, u*u+v*v))
                n1 += 1
            A = 7*v*v - 2*u*v - u*u
            if A > 0:
                L = 7*u*u - 2*u*v - v*v
                C = 6*u*v - u*u - v*v
                assert A*A + 6*A*L + L*L == 8*C*C
                second.add(key(A, L, C))
                n2 += 1
    assert first.isdisjoint(second)
    return n1, len(first), n2, len(second)

if __name__ == "__main__":
    expected = {
        100: (16, 16, 11, 11),
        1000: (158, 158, 94, 94),
        10000: (1593, 1593, 928, 928),
        100000: (15919, 15919, 9206, 9206),
        1000000: (159139, 159139, 91924, 91924),
    }
    print("B    triangle_parameters triangle_fields conic_parameters conic_fields")
    for height, target in expected.items():
        actual = count(height)
        print(height, *actual)
        assert actual == target, (height, actual, target)
    print("Both quartic counts agree with Appendix A.")
