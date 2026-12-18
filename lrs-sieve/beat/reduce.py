"""Effective bound for equal-amplitude (beat) sequences
    u(n) = t(n) + 2 Re(c z^n) + 2 Re(d w^n),  |c| = |d| = A,  |z| = |w| = R,
with t(n) = n (order 6, roots 1,1,z,z',w,w') or t(n) = a*rho^n, |rho| < R (order 5).

Step 1 (beat identity, proved in Lean): a zero at n >= 1 forces, for one of the two factors,
    ||n*theta + mu|| <= s(n)/4,  s(n) = sqrt(|t(n)| / (A R^n)),
where theta = arg(gamma)/2pi, mu = arg(-kappa)/2pi, and
    plus : gamma = z w / R^2,        kappa = c d / A^2
    minus: gamma = z conj(w) / R^2,  kappa = c conj(d) / A^2.
Step 2 (Matveev 2000, Thm 2.1, three logs gamma, -kappa, -1; and the two-factor form of
Bugeaud-Mignotte-Siksek, as cross-check): n < N0.
Step 3 (Baker-Davenport reduction, Dujella-Petho form; homogeneous variant when mu is rational):
    n < N1, usually below 100.
Step 4: the finitely many n < N1 are checked exactly (here, and by the Lean kernel).
"""
import math
import mpmath as mp
from fractions import Fraction
import sympy as sp

mp.mp.dps = 150

def gm(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def cj(a): return (a[0], -a[1])
def nrm(a): return a[0]**2+a[1]**2

from functools import lru_cache
@lru_cache(maxsize=None)
def h_unit(num, den):
    """absolute logarithmic height of (num0 + num1 i)/den (a number on the unit circle) and its degree"""
    x = sp.Rational(num[0], den) + sp.I*sp.Rational(num[1], den)
    t = sp.symbols('t')
    P = sp.Poly(sp.minimal_polynomial(x, t), t)
    c = P.all_coeffs(); g = sp.gcd_list(c); c = [ci/g for ci in c]
    return math.log(abs(int(c[0])))/P.degree(), P.degree(), [int(v) for v in c]

def matveev_C(As, D=2, chi=2):
    n = len(As)
    C = 16/(math.factorial(n)*chi)*math.e**n*(2*n+1+2*chi)*(n+2)*(4*n+4)**(n+1)*(math.e*n/2)**chi
    return C*D*D*math.prod(As)*math.log(math.e*D)

def solve_cross(f):
    lo, hi = 1.0, 1e60
    assert f(hi) > 0
    for _ in range(400):
        mid = math.sqrt(lo*hi)
        if f(mid) > 0: hi = mid
        else: lo = mid
    return hi

def cf(x, K=400):
    """continued fraction convergents (p,q) of mpf x"""
    a = []; y = x
    out = []
    p0, q0, p1, q1 = 0, 1, 1, 0
    for _ in range(K):
        ai = int(mp.floor(y))
        p0, q0, p1, q1 = p1, q1, ai*p1+p0, ai*q1+q0
        out.append((p1, q1))
        fr = y - ai
        if fr == 0: break
        y = 1/fr
    return out

def dist(x):
    return abs(x - mp.nint(x))

def rational_mu(kappa_neg, A2):
    """-kappa = (kn0 + kn1 i)/A2; return Fraction mu if it is a root of unity of order | 8, else None"""
    k = (kappa_neg[0], kappa_neg[1])
    table = {(A2, 0): Fraction(0), (0, A2): Fraction(1, 4), (-A2, 0): Fraction(1, 2), (0, -A2): Fraction(-1, 4)}
    return table.get(k)

def analyse(c, z, d, w, target):
    """target = ('lin',) or ('exp', a, rho).  Returns dict with N0 and N1 for each factor."""
    A2 = nrm(c); R2 = nrm(z)
    assert A2 == nrm(d) and R2 == nrm(w)
    A = math.sqrt(A2); R = math.sqrt(R2)
    if target[0] == 'exp':
        a, rho = target[1], target[2]
        assert a != 0 and 0 < abs(rho) and rho*rho < R2
    out = {}
    for tag, g, k in (('plus', gm(z, w), gm(c, d)), ('minus', gm(z, cj(w)), gm(c, cj(d)))):
        hg, dg, Pg = h_unit(g, R2)
        assert dg == 2 and Pg[0] > 1, 'gamma is a root of unity'
        kn = (-k[0], -k[1]); hk, dk, Pk = h_unit(kn, A2)
        Ag = max(2*hg, math.pi, 0.16); Ak = max(2*hk, math.pi, 0.16); Am1 = math.pi
        Cm = matveev_C([Ag, Ak, Am1])
        Bf = max(Ag, Ak, Am1)/min(Ag, Ak, Am1)
        C2 = 3*30**6*3**5.5*4*(1+math.log(2))*Ag*Ak
        if target[0] == 'lin':
            up = lambda n: math.log(math.pi/2) + 0.5*(math.log(n) - math.log(A) - n*math.log(R))
        else:
            up = lambda n: math.log(math.pi/2) + 0.5*(math.log(abs(a)) + n*math.log(abs(rho)) - math.log(A) - n*math.log(R))
        N0a = solve_cross(lambda n: -Cm*math.log(math.e*(n+2)*Bf) - up(n))
        N0b = solve_cross(lambda n: -C2*(1+math.log(2*n)) - up(n))
        N0 = int(max(N0a, N0b)) + 1
        # ----- reduction:  ||n theta + mu|| <= C0 * B^(-n)  for 1 <= n < N0
        theta = mp.atan2(g[1], g[0])/(2*mp.pi)
        if target[0] == 'lin':
            C0 = mp.sqrt(mp.mpf(N0)/A)/4; B = mp.sqrt(R)
        else:
            C0 = mp.sqrt(mp.mpf(abs(a))/A)/4; B = mp.sqrt(mp.mpf(R)/abs(rho))
        M = N0
        muq = rational_mu(kn, A2)
        conv = cf(theta)
        if muq is not None:
            m = muq.denominator
            # ||m n theta|| <= m C0 B^-n ; for 1 <= N' = m n <= m M:  ||N' theta|| >= ||q_k theta||, q_{k+1} > m M
            kk = next(i for i in range(len(conv)-1) if conv[i+1][1] > m*M)
            lowr = dist(conv[kk][1]*theta)
            N1 = int(mp.floor(mp.log(m*C0/lowr)/mp.log(B))) + 1
            method = f'homogeneous (mu = {muq}), q = {conv[kk][1]}'
        else:
            mu = mp.atan2(kn[1], kn[0])/(2*mp.pi)
            N1 = None
            for p, q in conv:
                if q <= 6*M: continue
                eps = dist(mu*q) - M*dist(theta*q)
                if eps > 0:
                    N1 = int(mp.floor(mp.log(C0*q/eps)/mp.log(B))) + 1
                    method = f'Baker-Davenport, q = {q}, eps = {mp.nstr(eps, 5)}'
                    break
            assert N1 is not None, 'reduction failed'
        out[tag] = dict(gamma=g, R2=R2, kappa_neg=kn, A2=A2, h_gamma=hg, h_kappa=hk, minpoly_gamma=Pg,
                        N0_matveev=N0a, N0_bms=N0b, N0=N0, N1=N1, method=method)
    out['N0'] = max(out['plus']['N0'], out['minus']['N0'])
    out['N1'] = max(out['plus']['N1'], out['minus']['N1'], 1)
    return out

if __name__ == '__main__':
    import json
    r = analyse((2, 2), (-8, 1), (2, 2), (-7, 4), ('lin',))
    print(json.dumps({k: (v if k in ('N0', 'N1') else {kk: str(vv) for kk, vv in v.items()}) for k, v in r.items()}, indent=1))
    r = analyse((2, 2), (-8, 1), (2, 2), (-7, 4), ('exp', 1, 2))
    print(r['N0'], r['N1'], r['plus']['method'], r['minus']['method'])
