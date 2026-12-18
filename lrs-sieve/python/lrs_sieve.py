#!/usr/bin/env python3
"""lrs-sieve: certify that an integer linear recurrence has no zero below 2^B.

Scope: recurrences whose characteristic polynomial has the root 1 with
multiplicity exactly 2, so that

    m*u(n) = a*n + b + w(n),   w satisfies Q(shift) w = 0,   P = (x-1)^2 Q,

with a != 0 (a "linear term").  This covers the SKOLEM-tool "New Hard"
order-six recurrence and its Frobenius-descent family.

Method (p-adic digit sieve).  For a prime p not dividing a*Q(0), pick
levels (L_k, q_k) with X^{L_k} = 1 in (Z/q_k)[X]/(Q).  Then w(n) mod q_k
depends only on n mod L_k.  If u(n) = 0 and n = c (mod L_k), then
a*n = -(b + w(c)) (mod q_k), which fixes n mod q_k; combining both
congruences fixes n mod L_{k+1} = lcm(L_k, q_k).  Each residue class
mod L_0 therefore has a single candidate, refined digit by digit.  Once
L_K >= N, a zero n < N in the class must equal the candidate c_K, so the
class is excluded below N unless c_K < N (then c_K is reported; it is a
genuine zero once the digits have stabilised, which the tool checks).

Conventions: u(n) = c_1 u(n-1) + ... + c_r u(n-r); polynomials are lists
of integer coefficients from degree 0 upward.
"""
from __future__ import annotations
import argparse, json, math, sys
from fractions import Fraction

# ---------- polynomials (low -> high) ----------

def pmul(A, B):
    R = [0] * (len(A) + len(B) - 1)
    for i, x in enumerate(A):
        if x:
            for j, y in enumerate(B):
                R[i + j] += x * y
    return R

def pdivmod_monic(A, M):
    """Divide A by monic M over Z."""
    A = list(A)
    d = len(M) - 1
    if len(A) - 1 < d:
        return [0], A
    Qt = [0] * (len(A) - d)
    for k in range(len(A) - 1, d - 1, -1):
        c = A[k]
        if c:
            Qt[k - d] = c
            for i in range(d + 1):
                A[k - d + i] -= c * M[i]
    return Qt, A[:d] if d else [0]

def charpoly(coeffs):
    """c_1..c_r -> P(x) = x^r - c_1 x^{r-1} - ... - c_r (low -> high)."""
    r = len(coeffs)
    return [-coeffs[r - 1 - i] for i in range(r)] + [1]

def peval(A, x):
    return sum(c * x**i for i, c in enumerate(A))

def pderiv(A):
    return [i * A[i] for i in range(1, len(A))]

def terms(coeffs, init, n):
    u = list(init)
    while len(u) < n:
        u.append(sum(c * u[-1 - i] for i, c in enumerate(coeffs)))
    return u[:n]

# ---------- arithmetic in (Z/q)[X]/(Q), Q monic of degree d ----------

def mulmod(A, B, Q, q):
    d = len(Q) - 1
    R = [0] * (2 * d - 1 if d else 1)
    for i, x in enumerate(A):
        if x:
            for j, y in enumerate(B):
                R[i + j] += x * y
    for k in range(len(R) - 1, d - 1, -1):
        c = R[k] % q
        if c:
            for i in range(d + 1):
                R[k - d + i] -= c * Q[i]
    return [x % q for x in R[:d]]

def xpow(e, Q, q):
    """X^e mod (Q, q), returned as d coefficients."""
    d = len(Q) - 1
    one = [1 % q] + [0] * (d - 1)
    base = ([0, 1 % q] + [0] * (d - 2)) if d >= 2 else [(-Q[0]) % q]
    res = one
    for bit in bin(e)[2:] if e else '':
        res = mulmod(res, res, Q, q)
        if bit == '1':
            res = mulmod(res, base, Q, q)
    return res

def is_one(R, q):
    return R[0] % q == 1 % q and all(x % q == 0 for x in R[1:])

# ---------- decomposition ----------

def decompose(coeffs, init):
    P = charpoly(coeffs)
    r = len(coeffs)
    Q, rem = pdivmod_monic(P, [1, -2, 1])
    if any(rem):
        raise ValueError("characteristic polynomial is not divisible by (x-1)^2")
    if peval(Q, 1) == 0:
        raise ValueError("root 1 has multiplicity > 2 (not supported)")
    u = terms(coeffs, init, r + 2)
    def appQ(seq, n):
        return sum(Q[i] * seq[n + i] for i in range(len(Q)))
    t0, t1 = appQ(u, 0), appQ(u, 1)
    Q1, dQ1 = peval(Q, 1), peval(pderiv(Q), 1)
    c = Fraction(t1 - t0, Q1)
    dd = (Fraction(t0) - c * dQ1) / Q1
    m = math.lcm(c.denominator, dd.denominator)
    a, b = int(c * m), int(dd * m)
    if a == 0:
        raise ValueError("no linear term (a = 0): the digit sieve does not apply")
    w0 = [m * u[i] - a * i - b for i in range(len(Q) - 1)]
    return dict(P=P, Q=Q, a=a, b=b, m=m, w0=w0)

# ---------- level search ----------

def small_primes(limit=60):
    return [p for p in range(2, limit) if all(p % k for k in range(2, int(p**0.5) + 1))]

def order_mod(Q, q, cap):
    one = [1 % q] + [0] * (len(Q) - 2)
    x = xpow(1, Q, q)
    cur = x
    for L in range(1, cap + 1):
        if cur == one:
            return L
        cur = mulmod(cur, x, Q, q)
    return None

def find_levels(dec, check_levels=12, cap=200000):
    """Return (p, L0, q0) such that the chain L_{k+1}=lcm(L_k,q_k), q_{k+1}=p q_k
    passes X^{L_k}=1 mod (Q,q_k) for the first check_levels levels;
    smallest L0 first."""
    Q, a = dec['Q'], dec['a']
    best = None
    for p in small_primes():
        if a % p == 0 or Q[0] % p == 0:
            continue
        for e0 in range(1, 12):
            q0 = p ** e0
            if q0 > 10**7:
                break
            L0 = order_mod(Q, q0, cap)
            if L0 is None:
                break
            L, q, ok = L0, q0, True
            for _ in range(check_levels):
                if not is_one(xpow(L, Q, q), q):
                    ok = False
                    break
                L, q = math.lcm(L, q), q * p
            if ok:
                K = levels_needed(p, L0, q0, 1 << 64)
                cand = (L0 * K * max(1, (L0 * q0).bit_length()), L0, p, q0)
                if best is None or cand < best:
                    best = cand
                break
    if best is None:
        raise ValueError("no suitable prime/level found")
    _, L0, p, q0 = best
    return p, L0, q0

# ---------- the sieve ----------

def wval(dec, c, q):
    R = xpow(c, dec['Q'], q)
    return sum(R[i] * dec['w0'][i] for i in range(len(R))) % q

def crt(c, L, d, q):
    g = math.gcd(L, q)
    if (c - d) % g:
        return None
    M = L // g * q
    # solve c + L t = d (mod q)
    t = ((d - c) // g * pow(L // g, -1, q // g)) % (q // g)
    return (c + L * t) % M

def levels_needed(p, L0, q0, N):
    L, q, K = L0, q0, 0
    while L < N:
        L, q, K = math.lcm(L, q), q * p, K + 1
    return K

def chain(dec, r0, p, L0, q0, N, extra=64, coeffs=None, init=None):
    """Follow class r0 mod L0.  Returns (chain, dead, status): the successive
    candidates (each the class representative mod the next level modulus),
    whether the class died, and for a surviving candidate below N whether it
    is a genuine zero.  The chain stops at the first level with L >= N where
    the candidate is >= N or a genuine zero; a candidate below N that is not
    a zero is refined further until it leaves [0, N)."""
    a, b, Q = dec['a'], dec['b'], dec['Q']
    c, L, q, out = r0, L0, q0, []
    def step(c, L, q):
        W = wval(dec, c, q)
        d = (-(b + W) * pow(a, -1, q)) % q
        return crt(c, L, d, q)
    while True:
        if L >= N:
            if c >= N:
                return out, False, None
            # is c a genuine zero?  exact check when small, else stability
            if c < 20000 and coeffs is not None:
                if terms(coeffs, init, c + 1)[c] == 0:
                    return out, False, 'zero'
            else:
                cc, LL, qq, stable = c, L, q, True
                for _ in range(extra):
                    e = step(cc, LL, qq)
                    if e is None or e != cc:
                        stable = False
                        break
                    LL, qq = math.lcm(LL, qq), qq * p
                if stable:
                    return out, False, 'stable'
        e = step(c, L, q)
        if e is None:
            return out, True, None
        out.append(e)
        c, L, q = e, math.lcm(L, q), q * p

def level_list(dec, p, L0, q0, count):
    out, L, q = [], L0, q0
    for _ in range(count):
        if not is_one(xpow(L, dec['Q'], q), q):
            raise AssertionError(f"X^L != 1 mod (Q, q) at L={L}, q={q}")
        out.append((L, q, pow(dec['a'], -1, q)))
        L, q = math.lcm(L, q), q * p
    return out

def sieve(coeffs, init, bits=64, p=None, L0=None, q0=None):
    dec = decompose(coeffs, init)
    if p is None:
        p, L0, q0 = find_levels(dec)
    N = 1 << bits
    classes, zeros, kinds = [], set(), {}
    for r0 in range(L0):
        ch, dead, status = chain(dec, r0, p, L0, q0, N, coeffs=coeffs, init=init)
        classes.append((ch, dead))
        if not dead:
            c = ch[-1] if ch else r0
            if c < N:
                zeros.add(c)
                kinds[c] = status
    depth = max(len(ch) + (1 if dead else 0) for ch, dead in classes)
    levels = level_list(dec, p, L0, q0, depth)
    Lfin = levels[-1][0] if levels else L0
    Lfin = max(Lfin, math.lcm(levels[-1][0], levels[-1][1])) if levels else L0
    fuel = max(Lfin, max((max(ch) for ch, _ in classes if ch), default=0)).bit_length() + 1
    return dict(dec=dec, p=p, L0=L0, q0=q0, bits=bits, N=N, levels=levels,
                classes=classes, zeros=sorted(zeros), fuel=fuel, zero_kind=kinds,
                dead=sum(1 for _, d in classes if d),
                large=sum(1 for ch, d in classes if not d and (ch[-1] if ch else 0) >= N))

def emit_lean(name, coeffs, init, res):
    dec = res['dec']
    r = len(coeffs)
    L = lambda xs: '[' + ', '.join(str(x) for x in xs) + ']'
    lv = ',\n    '.join(f'⟨{a}, {b}, {c}⟩' for a, b, c in res['levels'])
    cl = ',\n    '.join(f'(chain_{i}, {"true" if d else "false"})' for i, (ch, d) in enumerate(res['classes']))
    chaindefs = '\n'.join(f'def chain_{i} : List Nat := {L(ch)}' for i, (ch, d) in enumerate(res['classes']))
    rhs = ' + '.join(f'({c}) * u (n+{r-1-i})' for i, c in enumerate(coeffs))
    defs = '\n'.join(f'  | {i} => {v}' for i, v in enumerate(init))
    zs = res['zeros']
    concl = (f"∀ n, n < 2^{res['bits']} → u n ≠ 0" if not zs else
             f"∀ n, n < 2^{res['bits']} → u n = 0 → n ∈ ({L(zs)} : List Nat)")
    proof = ("fun n h hz => by have := sound_of cert hdr levs cls u u_rec u_init n h hz; simp [cert] at this"
             if not zs else "sound_of cert hdr levs cls u u_rec u_init")
    nlev, ncls = len(res['levels']), len(res['classes'])
    levthms = '\n'.join(f"theorem lev_{k} : levelOK cert (cert.levels.getD {k} ⟨1, 1, 0⟩) = true := by decide +kernel" for k in range(nlev))
    levmatch = '\n'.join(f"    | {k}, _ => exact lev_{k}" for k in range(nlev))
    blocks = []
    for i, (ch, d) in enumerate(res['classes']):
        n = len(ch)
        dd = "true" if d else "false"
        sts = '\n'.join(
            f"theorem st_{i}_{k} : stepOK cert (cert.levels.getD {k} dfl) (Lat (L0 cert) cert.levels {k}) "
            f"(cat {i} chain_{i} {k}) (chain_{i}.getD {k} 0) = true := by decide +kernel" for k in range(n))
        stmatch = '\n'.join(f"      | {k}, _ => exact st_{i}_{k}" for k in range(n))
        blocks.append(f"""{sts}

theorem en_{i} : walk cert (Lat (L0 cert) cert.levels {n}) (cat {i} chain_{i} {n})
    (cert.levels.drop {n}) [] {dd} = true := by decide +kernel

theorem cls_{i} : walk cert (L0 cert) {i} cert.levels (cert.classes.getD {i} ([], false)).1
    (cert.classes.getD {i} ([], false)).2 = true := by
  show walk cert (L0 cert) {i} cert.levels chain_{i} {dd} = true
  apply walk_of_steps cert {dd} chain_{i} cert.levels (L0 cert) {i} (by decide +kernel)
  · intro k hk
    match k, hk with
{stmatch}
      | _+{n}, h => simp only [chain_{i}, List.length_cons, List.length_nil] at h; omega
  · exact en_{i}
""")
    clsthms = '\n'.join(blocks)
    clsmatch = '\n'.join(f"  | {i}, _ => exact cls_{i}" for i in range(ncls))
    return f"""import LrsSieve.Sieve
/-! Certificate generated by lrs-sieve (python/lrs_sieve.py).
Recurrence: u(n) = {' + '.join(f'({c})·u(n-{i+1})' for i, c in enumerate(coeffs))},
initial values {L(init)}.
Decomposition m·u(n) = a·n + b + w(n): m = {dec['m']}, a = {dec['a']}, b = {dec['b']}.
Prime p = {res['p']}, L0 = {res['L0']}, q0 = {res['q0']}, {len(res['levels'])} levels,
{res['L0']} residue classes ({res['dead']} die, {res['large']} end above 2^{res['bits']}).
-/
namespace {name}
open LrsSieve
set_option maxRecDepth 100000

{chaindefs}

def cert : Cert where
  P := {L(dec['P'])}
  init := {L(init)}
  Q0 := {L(dec['Q'][:-1])}
  a := {dec['a']}
  b := {dec['b']}
  m := {dec['m']}
  fuel := {res['fuel']}
  N := 2^{res['bits']}
  levels := [
    {lv}]
  classes := [
    {cl}]
  zeros := {L(zs)}

theorem hdr : header cert = true := by decide +kernel

{levthms}

theorem levs : ∀ lv ∈ cert.levels, levelOK cert lv = true :=
  all_of_getD cert.levels ⟨1, 1, 0⟩ (levelOK cert) (by
    intro k hk
    match k, hk with
{levmatch}
    | _+{nlev}, h => simp only [cert, List.length_cons, List.length_nil] at h; omega)

{clsthms}

theorem cls : ∀ i, i < cert.classes.length →
    walk cert (L0 cert) i cert.levels (cert.classes.getD i ([], false)).1
      (cert.classes.getD i ([], false)).2 = true := by
  intro i hi
  match i, hi with
{clsmatch}
  | _+{ncls}, h => simp only [cert, List.length_cons, List.length_nil] at h; omega

/-- The recurrence itself. -/
def u : Nat → Int
{defs}
  | n+{r} => {rhs}

theorem u_rec : ∀ n, ap cert.P u n = 0 := by
  intro n
  have h : u (n+{r}) = {rhs} := rfl
  simp only [cert, ap, Nat.add_assoc, Nat.reduceAdd]
  simp only [Nat.add_zero] at h
  omega

theorem u_init : ∀ i, i < cert.init.length → u i = cert.init.getD i 0 := by decide

theorem main : {concl} := {proof}

#print axioms main
end {name}
"""

def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--coeffs', required=True, help='c_1,...,c_r of u(n)=sum c_i u(n-i)')
    ap.add_argument('--init', required=True, help='u(0),...,u(r-1)')
    ap.add_argument('--bits', type=int, default=64)
    ap.add_argument('--lean', help='write a Lean certificate to this file')
    ap.add_argument('--name', default='Cert1', help='Lean namespace for the certificate')
    args = ap.parse_args()
    coeffs = [int(x) for x in args.coeffs.split(',')]
    init = [int(x) for x in args.init.split(',')]
    res = sieve(coeffs, init, args.bits)
    # verify reported zeros exactly
    zs = res['zeros']
    if zs and max(zs) <= 20000:
        u = terms(coeffs, init, max(zs) + 1)
        res['zeros_verified'] = all(u[z] == 0 for z in zs)
    if args.lean:
        open(args.lean, 'w').write(emit_lean(args.name, coeffs, init, res))
    summary = {k: res[k] for k in ('p', 'L0', 'q0', 'bits', 'fuel', 'dead', 'large', 'zeros', 'zero_kind')}
    summary['levels'] = len(res['levels'])
    summary['decomposition'] = {k: res['dec'][k] for k in ('a', 'b', 'm')}
    if 'zeros_verified' in res:
        summary['zeros_verified'] = res['zeros_verified']
    print(json.dumps(summary, indent=1))

if __name__ == '__main__':
    main()
