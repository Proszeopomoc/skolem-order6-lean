"""The 4,851-sequence benchmark of DOAM Engine 1.1 (doam-engine/benchmark.py),
rewritten as integer recurrences for lrs-sieve.

Each instance is u(n) = n + 2 Re(c z^n) + 2 Re(d w^n) with Gaussian integers
c, z, d, w; root pairs (z, w) and coefficients exactly as in benchmark.py
(the docstring there: "root pairs and coefficient set from PR14/18").
The characteristic polynomial is (x-1)^2 (x^2 - 2 Re z x + |z|^2)(x^2 - 2 Re w x + |w|^2).
DOAM 1.1 status per instance (1758 CERTIFIED_BY_CRITERION, 366 ZERO,
2727 UNKNOWN) is read from doam_status.json when present.
"""
import json, os
from itertools import product

PAIRS = [((-8,1),(-7,4)),((-9,2),(-7,6)),((-12,1),(-9,8)),((-13,4),(-11,8)),((-14,3),(-13,6)),
         ((-14,5),(-11,10)),((-16,3),(-12,11)),((-17,4),(-16,7)),((-18,1),(-17,6)),((-19,2),(-14,13)),
         ((-19,4),(-16,11))]
COEFS = [(k,0) for k in range(-6,7) if k]+[(0,k) for k in (1,2,3)]+[(k,k) for k in (1,2,3)]+[(k,-k) for k in (1,2,3)]

def dataset():
    return [((a,z),(b,w)) for z,w in PAIRS for a,b in product(COEFS, repeat=2)]

def gmul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

def value(terms, n):
    s = n
    for c, z in terms:
        p = (1, 0)
        for _ in range(n):
            p = gmul(p, z)
        s += 2*gmul(c, p)[0]
    return s

def polymul(A, B):
    R = [0]*(len(A)+len(B)-1)
    for i, x in enumerate(A):
        for j, y in enumerate(B):
            R[i+j] += x*y
    return R

def recurrence(terms):
    """(coeffs c_1..c_6 of u(n) = sum c_i u(n-i), initial values u(0..5))."""
    P = [1, -2, 1]
    for _, z in terms:
        P = polymul(P, [z[0]**2+z[1]**2, -2*z[0], 1])   # low -> high
    r = len(P)-1
    coeffs = [-P[r-1-i] for i in range(r)]
    init = [value(terms, n) for n in range(r)]
    return coeffs, init

def load(status_file=os.path.join(os.path.dirname(__file__), 'doam_status.json')):
    st = json.load(open(status_file)) if os.path.exists(status_file) else {}
    out = []
    for i, t in enumerate(dataset()):
        coeffs, init = recurrence(t)
        out.append(dict(id=i, terms=t, coeffs=coeffs, init=init, doam=st.get(str(i))))
    return out

if __name__ == '__main__':
    ds = load()
    print(len(ds), ds[0])
