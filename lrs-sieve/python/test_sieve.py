"""Tests for lrs_sieve: New Hard, family members, planted zeros, another
recurrence, and a randomised soundness check against brute force."""
import random, time
from lrs_sieve import sieve, terms, pmul

C = [10, -19, 532, -5267, 8970, -4225]
I = [76, 499, 4134, 37393, 228720, 1799543]
S = [x - i for i, x in enumerate(terms(C, I, 400))]   # S(n) = u(n) - n


def family(c, d, n0=None):
    """E(c,d,m) = m + 65^c S(m+d); with n0: shifted so that u(n0) = 0."""
    vals = [m + 65**c * S[m + d] for m in range(6)]
    if n0 is not None:
        z = n0 + 65**c * S[n0 + d]
        vals = [v - z for v in vals]
    return vals


def brute_zeros(coeffs, init, n):
    return [i for i, v in enumerate(terms(coeffs, init, n)) if v == 0]


def random_soundness(trials=150, bits=11):
    """Random u(n) = a n + b + w(n) with random Q; the sieve's zero list must
    contain every zero below 2^bits found by brute force."""
    rnd = random.Random(7)
    good, found, used = True, 0, 0
    for _ in range(trials):
        d = rnd.randint(1, 3)
        Q = [rnd.randint(-9, 9) for _ in range(d)] + [1]
        if Q[0] == 0 or sum(Q) == 0:
            continue
        P = pmul(Q, [1, -2, 1])
        r = len(P) - 1
        coeffs = [-P[r - 1 - i] for i in range(r)]
        init = [rnd.randint(-30, 30) for _ in range(r)]
        try:
            res = sieve(coeffs, init, bits)
        except ValueError:
            continue
        used += 1
        bz = brute_zeros(coeffs, init, 1 << bits)
        found += len(bz)
        if not set(bz) <= set(res['zeros']):
            print("UNSOUND", coeffs, init, bz, res['zeros'])
            good = False
    print(f"random soundness: {used} sequences, {found} brute-force zeros below 2^{bits}, "
          + ("all covered" if good else "FAILED"))
    return good


def run():
    ok = True
    t = time.time()
    r = sieve(C, I, 64)
    print("New Hard 64 bits: p =", r['p'], "L0 =", r['L0'], "levels =", len(r['levels']),
          "zeros", r['zeros'], f"{time.time()-t:.1f}s")
    ok &= r['zeros'] == []
    for c, d in [(0, 1), (1, 0), (2, 3), (1, 5)]:
        init = family(c, d)
        r = sieve(C, init, 64)
        bz = brute_zeros(C, init, 300)
        print(f"E({c},{d}): zeros {r['zeros']}  brute<300 {bz}")
        ok &= set(bz) <= set(r['zeros'])
    rnd = random.Random(1)
    for _ in range(4):
        c, d, n0 = rnd.randint(0, 2), rnd.randint(0, 5), rnd.randint(0, 200)
        init = family(c, d, n0)
        r = sieve(C, init, 64)
        bz = brute_zeros(C, init, 300)
        print(f"planted zero n0={n0} in E({c},{d}): sieve {r['zeros']}  brute<300 {bz}")
        ok &= n0 in r['zeros'] and set(bz) <= set(r['zeros'])
    # u(n) = n - 7 + 3*2^n (zero at n = 1), P = (x-1)^2 (x-2)
    r = sieve([4, -5, 2], [-4, 0, 6], 64)
    print("n-7+3*2^n: zeros", r['zeros'])
    ok &= r['zeros'] == [1]
    ok &= random_soundness()
    print("ALL OK" if ok else "FAILURE")
    return ok


if __name__ == '__main__':
    run()
