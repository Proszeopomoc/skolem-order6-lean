#!/usr/bin/env python3
"""Multi-prime version of lrs-sieve (the local-zero pinning idea of
skolem-2520 PR #12, generalised and certified).

State: a zero n satisfies n = c (mod M).  A step uses a modulus q (a prime or
a prime power) with X^L = 1 in (Z/q)[X]/(Q) for some L dividing M.  Then
w(n) = w(c mod L) (mod q), so a*n = -(b + w(c mod L)) (mod q) fixes n mod q,
and with n = c (mod M) it fixes n mod lcm(M, q).  Each residue class mod the
starting modulus carries its own candidate; a class dies when the two
congruences are incompatible.
"""
import math, time, sys
sys.set_int_max_str_digits(0)
from lrs_sieve import decompose, xpow, is_one, mulmod, small_primes, wval


def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b'\0\0'
    for i in range(2, int(n ** .5) + 1):
        if s[i]:
            s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def wperiodic(dec, L, q):
    d = len(dec['Q']) - 1
    return all(wval(dec, L + i, q) == wval(dec, i, q) % q for i in range(d))


def order(dec, q, p, k):
    """Least period L of the specific sequence w modulo q = p^k (w(n+L) = w(n)
    mod q for all n), searched among divisors of exponents built from p^i - 1;
    None if none found.  (Checking d consecutive values suffices, since the
    difference w(n+L) - w(n) satisfies the monic recurrence Q.)"""
    Q = dec['Q']
    d = len(Q) - 1
    if Q[0] % p == 0:
        return None
    for E0 in [p - 1, p * p - 1] + [p ** i - 1 for i in range(3, d + 1)] + \
              [math.lcm(*[p ** i - 1 for i in range(1, d + 1)])]:
        for extra in range(0, 3):
            E = E0 * p ** (k - 1 + extra) if k + extra >= 1 else E0
            if wperiodic(dec, E, q):
                for r, e in factor(E0).items():
                    for _ in range(e):
                        if wperiodic(dec, E // r, q):
                            E //= r
                        else:
                            break
                while E % p == 0 and wperiodic(dec, E // p, q):
                    E //= p
                return E
    return None


def plan(dec, bound_bits, start, pmax=200000, verbose=False):
    """Greedy list of steps (L, q, ainv) growing M from `start` past 2^bound_bits."""
    Q, a = dec['Q'], dec['a']
    N = 1 << bound_bits
    M, steps = start, []
    ps = [p for p in primes_upto(pmax) if a % p and Q[0] % p]
    ordcache = {}
    def ordq(p, k):
        key = (p, k)
        if key not in ordcache:
            ordcache[key] = order(dec, p ** k, p, k)
        return ordcache[key]
    progress = True
    target = N << 64          # room to refine a candidate below N
    while M < target and progress:
        progress = False
        for p in ps:
            if M >= target:
                break
            k = 1
            while M % p ** k == 0:
                k += 1
            if p > 50 and k > 1:
                continue                      # keep big primes to first power
            L = ordq(p, k)
            if L is None or M % L:
                continue
            q = p ** k
            steps.append((L, q, pow(a, -1, q)))
            M = math.lcm(M, q)
            progress = True
    return steps, M, M >= target


def chains(dec, steps, start, N):
    a, b = dec['a'], dec['b']
    out = []
    for r0 in range(start):
        c, M, ch, dead = r0, start, [], False
        for (L, q, ainv) in steps:
            if M >= N and c >= N:
                break
            R = xpow(c % L, dec['Q'], q)
            W = sum(R[i] * dec['w0'][i] for i in range(len(R))) % q
            d = (ainv * (-(b + W))) % q
            g = math.gcd(M, q)
            if (c - d) % g:
                dead = True
                break
            # solve e = c (mod M), e = d (mod q)
            t = ((d - c) // g * pow(M // g, -1, q // g)) % (q // g)
            e = c + M * t
            M2 = M // g * q
            ch.append(e % M2)
            c, M = e % M2, M2
        out.append((ch, dead, c))
    return out


if __name__ == '__main__':
    C = [10, -19, 532, -5267, 8970, -4225]
    I = [76, 499, 4134, 37393, 228720, 1799543]
    bits = int(sys.argv[1]) if len(sys.argv) > 1 else 3322
    dec = decompose(C, I)
    t = time.time()
    steps, M, ok = plan(dec, bits, 1)
    print('steps', len(steps), 'reached', ok, 'log2 M', M.bit_length(), 'max q', max(s[1] for s in steps), round(time.time() - t, 1), 's')
    t = time.time()
    ch = chains(dec, steps, 1, 1 << bits)
    alive = [(i, c) for i, (x, dead, c) in enumerate(ch) if not dead]
    print('c mod 48 =', alive[0][1] % 48 if alive else None)
    print('alive classes', len(alive), [ (i, c.bit_length(), c < (1 << bits)) for i, c in alive][:5],
          'chain lengths', [len(x) for x, d, c in ch], round(time.time() - t, 1), 's')


def certify(coeffs, init, N, name, start=1, pmax=200000):
    """Plan, chains and a Lean certificate (SieveCRT) for bound N."""
    dec = decompose(coeffs, init)
    steps, M, ok = plan(dec, N.bit_length(), start, pmax)
    if not ok:
        raise ValueError("plan did not reach the bound")
    ch = chains(dec, steps, start, N)
    used = max(len(x) + (1 if d else 0) for x, d, c in ch)
    steps = steps[:used]
    zeros = sorted({c for x, d, c in ch if not d and c < N})
    Ms = [start]
    for (_, q, _) in steps:
        Ms.append(math.lcm(Ms[-1], q))
    d = len(dec['Q']) - 1
    fuel = max(max(L for L, q, a in steps) + d, max((c % L for x, dd, c in ch for (L, q, a) in steps), default=0)).bit_length() + 1
    L = lambda xs: '[' + ', '.join(str(x) for x in xs) + ']'
    r = len(coeffs)
    rhs = ' + '.join(f'({c}) * u (n+{r-1-i})' for i, c in enumerate(coeffs))
    defs = '\n'.join(f'  | {i} => {v}' for i, v in enumerate(init))
    chaindefs = '\n'.join(f'def chain_{i} : List Nat := {L(x)}' for i, (x, dd, c) in enumerate(ch))
    lv = ',\n    '.join(f'⟨{a}, {b}, {c}⟩' for a, b, c in steps)
    cl = ', '.join(f'(chain_{i}, {"true" if dd else "false"})' for i, (x, dd, c) in enumerate(ch))
    nlev, ncls = len(steps), len(ch)
    levthms = '\n'.join(f"theorem lev_{k} : levelOKW cert (cert.levels.getD {k} dfl) = true := by decide +kernel" for k in range(nlev))
    levmatch = '\n'.join(f"    | {k}, _ => exact lev_{k}" for k in range(nlev))
    blocks = []
    for i, (x, dd, c) in enumerate(ch):
        n = len(x); db = "true" if dd else "false"
        sts = '\n'.join(f"theorem st_{i}_{k} : stepOKG cert (cert.levels.getD {k} dfl) (Ms.getD {k} 0) (cat {i} chain_{i} {k}) (chain_{i}.getD {k} 0) = true ∧ Ms.getD {k+1} 0 = Nat.lcm (Ms.getD {k} 0) (cert.levels.getD {k} dfl).q := by decide +kernel" for k in range(n))
        stm = '\n'.join(f"      | {k}, _ => exact st_{i}_{k}" for k in range(n))
        blocks.append(f"""{sts}

theorem en_{i} : walkG cert (Ms.getD {n} 0) (cat {i} chain_{i} {n}) (cert.levels.drop {n}) [] {db} = true := by decide +kernel

theorem cls_{i} : walkG cert M0 {i} cert.levels (cert.classes.getD {i} ([], false)).1
    (cert.classes.getD {i} ([], false)).2 = true := by
  show walkG cert (Ms.getD 0 0) {i} cert.levels chain_{i} {db} = true
  apply walkG_of_stepsM cert {db} chain_{i} cert.levels Ms {i} (by decide +kernel)
  · intro k hk
    match k, hk with
{stm}
      | _+{n}, h => simp only [chain_{i}, List.length_cons, List.length_nil] at h; omega
  · exact en_{i}
""")
    clsmatch = '\n'.join(f"  | {i}, _ => exact cls_{i}" for i in range(ncls))
    Nexpr = f"10^{len(str(N))-1}" if N == 10 ** (len(str(N)) - 1) else (f"2^{N.bit_length()-1}" if N == 1 << (N.bit_length() - 1) else str(N))
    concl = (f"∀ n, n < {Nexpr} → u n ≠ 0" if not zeros else f"∀ n, n < {Nexpr} → u n = 0 → n ∈ ({L(zeros)} : List Nat)")
    proof = ("fun n h hz => by have := sound_ofG cert M0 hdr levs cls u u_rec u_init n h hz; simp [cert] at this"
             if not zeros else "sound_ofG cert M0 hdr levs cls u u_rec u_init")
    src = f"""import LrsSieve.SieveCRT
/-! Multi-prime certificate generated by lrs-sieve (python/crt_sieve.py).
Recurrence u(n) = {' + '.join(f'({c})·u(n-{i+1})' for i, c in enumerate(coeffs))},
initial values {L(init)}; bound N = {Nexpr}.
{nlev} steps (largest modulus {max(q for _, q, _ in steps)}), {ncls} starting class(es).
-/
namespace {name}
open LrsSieve
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def M0 : Nat := {start}

/-- The modulus before each step. -/
def Ms : List Nat := {L(Ms)}

{chaindefs}

def cert : Cert where
  P := {L(dec['P'])}
  init := {L(init)}
  Q0 := {L(dec['Q'][:-1])}
  a := {dec['a']}
  b := {dec['b']}
  m := {dec['m']}
  fuel := {fuel}
  N := {Nexpr}
  levels := [
    {lv}]
  classes := [{cl}]
  zeros := {L(zeros)}

theorem hdr : headerG cert M0 = true := by decide +kernel

{levthms}

theorem levs : ∀ lv ∈ cert.levels, levelOKW cert lv = true :=
  all_of_getD cert.levels dfl (levelOKW cert) (by
    intro k hk
    match k, hk with
{levmatch}
    | _+{nlev}, h => simp only [cert, List.length_cons, List.length_nil] at h; omega)

{chr(10).join(blocks)}

theorem cls : ∀ i, i < cert.classes.length →
    walkG cert M0 i cert.levels (cert.classes.getD i ([], false)).1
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
    return src, dict(steps=nlev, classes=ncls, zeros=zeros, maxq=max(q for _, q, _ in steps), fuel=fuel)


def certify_split(coeffs, init, N, name, outdir, chunk=150, pmax=200000):
    """Compact (single class, M0 = 1) certificate split into modules:
    <name>/Cert.lean, <name>/Lev<j>.lean, <name>/St<j>.lean, <name>/Main.lean."""
    import os
    dec = decompose(coeffs, init)
    steps, M, ok = plan(dec, N.bit_length(), 1, pmax)
    if not ok:
        raise ValueError("plan did not reach the bound")
    (x, dead, cfin), = chains(dec, steps, 1, N)
    if dead:
        raise ValueError("class died: no zero at all (use the walk certificate)")
    K = len(x)
    steps = steps[:K]
    zeros = [cfin] if cfin < N else []
    d = len(dec['Q']) - 1
    fuel = (max(L for L, q, a in steps) + d).bit_length() + 1
    Lst = lambda xs: '[' + ', '.join(str(v) for v in xs) + ']'
    r = len(coeffs)
    rhs = ' + '.join(f'({c}) * u (n+{r-1-i})' for i, c in enumerate(coeffs))
    defs = '\n'.join(f'  | {i} => {v}' for i, v in enumerate(init))
    Nexpr = f"10^{len(str(N))-1}" if N == 10 ** (len(str(N)) - 1) else str(N)
    ns = name
    os.makedirs(os.path.join(outdir, name), exist_ok=True)
    lv = ',\n    '.join(f'⟨{a}, {b}, {c}⟩' for a, b, c in steps)
    hdr = f"""import LrsSieve.SieveCRT
/-! Compact multi-prime certificate generated by lrs-sieve (python/crt_sieve.py).
Recurrence u(n) = {' + '.join(f'({c})·u(n-{i+1})' for i, c in enumerate(coeffs))},
initial values {Lst(init)}; bound N = {Nexpr}; {K} steps, largest modulus {max(q for _, q, _ in steps)}.
-/
namespace {ns}
open LrsSieve
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def cfin : Nat := {cfin}

def cert : Cert where
  P := {Lst(dec['P'])}
  init := {Lst(init)}
  Q0 := {Lst(dec['Q'][:-1])}
  a := {dec['a']}
  b := {dec['b']}
  m := {dec['m']}
  fuel := {fuel}
  N := {Nexpr}
  levels := [
    {lv}]
  classes := [([], false)]
  zeros := {Lst(zeros)}

end {ns}
"""
    open(os.path.join(outdir, name, 'Cert.lean'), 'w').write(hdr)
    chunks = [(lo, min(chunk, K - lo)) for lo in range(0, K, chunk)]
    for j, (lo, n) in enumerate(chunks):
        levs = '\n'.join(f"theorem lev_{k} : levelOKW cert (cert.levels.getD {k} dfl) = true := by decide +kernel" for k in range(lo, lo + n))
        sts = '\n'.join(f"theorem st_{k} : stepOKG cert (cert.levels.getD {k} dfl) (LatG 1 cert.levels {k}) (cfin % LatG 1 cert.levels {k}) (cfin % LatG 1 cert.levels {k+1}) = true := by decide +kernel" for k in range(lo, lo + n))
        lm = '\n'.join(f"  | {k - lo}, _ => exact lev_{k}" for k in range(lo, lo + n))
        sm = '\n'.join(f"  | {k - lo}, _ => exact st_{k}" for k in range(lo, lo + n))
        body = f"""import {ns}.Cert
namespace {ns}
open LrsSieve
set_option maxRecDepth 100000

{levs}

{sts}

theorem levChunk{j} : ∀ k, {lo} ≤ k → k < {lo + n} → levelOKW cert (cert.levels.getD k dfl) = true := by
  intro k h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, k = {lo} + i := ⟨k - {lo}, by omega⟩
  match i, (by omega : i < {n}) with
{lm}
  | _+{n}, h => omega

theorem stChunk{j} : ∀ k, {lo} ≤ k → k < {lo + n} →
    stepOKG cert (cert.levels.getD k dfl) (LatG 1 cert.levels k) (cfin % LatG 1 cert.levels k) (cfin % LatG 1 cert.levels (k+1)) = true := by
  intro k h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, k = {lo} + i := ⟨k - {lo}, by omega⟩
  match i, (by omega : i < {n}) with
{sm}
  | _+{n}, h => omega

end {ns}
"""
        open(os.path.join(outdir, name, f'Chunk{j}.lean'), 'w').write(body)
    imports = '\n'.join(f'import {ns}.Chunk{j}' for j in range(len(chunks)))
    levcases = '\n'.join(f"  · by_cases h : k < {lo + n}\n    · exact levChunk{j} k (by omega) h" for j, (lo, n) in enumerate(chunks))
    stcases = '\n'.join(f"  · by_cases h : k < {lo + n}\n    · exact stChunk{j} k (by omega) h" for j, (lo, n) in enumerate(chunks))
    def cascade(fn):
        out = "  intro k hk\n"
        for j, (lo, n) in enumerate(chunks):
            ind = "  " * (j + 1)
            if j < len(chunks) - 1:
                out += f"{ind}by_cases h{j} : k < {lo + n}\n{ind}· exact {fn}{j} k (by omega) h{j}\n{ind}· "[:-2] + "\n"
            else:
                out += f"{ind}exact {fn}{j} k (by omega) (by omega)\n"
        return out
    # simpler explicit cascade
    def cascade2(fn, bound):
        lines = ["  intro k hk"]
        for j, (lo, n) in enumerate(chunks):
            if j < len(chunks) - 1:
                lines.append(f"  if h{j} : k < {lo + n} then exact {fn}{j} k (by omega) h{j} else")
            else:
                lines.append(f"  exact {fn}{j} k (by omega) (by omega)")
        return '\n'.join(lines)
    concl = (f"∀ n, n < {Nexpr} → u n ≠ 0" if not zeros else f"∀ n, n < {Nexpr} → u n = 0 → n ∈ ({Lst(zeros)} : List Nat)")
    proof = ("fun n h hz => by have := sound_closed1 cert hdr levs cfin " + str(K) + " hK hst hend u u_rec u_init n h hz; simp [cert] at this"
             if not zeros else f"sound_closed1 cert hdr levs cfin {K} hK hst hend u u_rec u_init")
    main = f"""{imports}
namespace {ns}
open LrsSieve
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem hdr : headerG cert 1 = true := by decide +kernel

theorem hK : {K} ≤ cert.levels.length := by decide +kernel

theorem levAll : ∀ k, k < cert.levels.length → levelOKW cert (cert.levels.getD k dfl) = true := by
  have hl : cert.levels.length = {K} := by decide +kernel
  rw [hl]
{cascade2('levChunk', K)}

theorem levs : ∀ lv ∈ cert.levels, levelOKW cert lv = true :=
  all_of_getD cert.levels dfl (levelOKW cert) levAll

theorem hst : ∀ k, k < {K} → stepOKG cert (cert.levels.getD k dfl) (LatG 1 cert.levels k) (cfin % LatG 1 cert.levels k) (cfin % LatG 1 cert.levels (k+1)) = true := by
{cascade2('stChunk', K)}

theorem hend : endOK cert (LatG 1 cert.levels {K}) (cfin % LatG 1 cert.levels {K}) = true := by decide +kernel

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
end {ns}
"""
    open(os.path.join(outdir, name, 'Main.lean'), 'w').write(main)
    return dict(steps=K, chunks=len(chunks), zeros=zeros, fuel=fuel, cfin_bits=cfin.bit_length())


def certify_ck(coeffs, init, N, name, outdir, chunk=60, pmax=200000):
    """Compact certificate with modulus checkpoints at chunk boundaries."""
    import os
    dec = decompose(coeffs, init)
    steps, M, ok = plan(dec, N.bit_length(), 1, pmax)
    if not ok:
        raise ValueError("plan did not reach the bound")
    (x, dead, cfin), = chains(dec, steps, 1, N)
    if dead:
        raise ValueError("class died")
    K = len(x); steps = steps[:K]
    zeros = [cfin] if cfin < N else []
    d = len(dec['Q']) - 1
    fuel = (max(L for L, q, a in steps) + d).bit_length() + 1
    Lst = lambda xs: '[' + ', '.join(str(v) for v in xs) + ']'
    r = len(coeffs)
    rhs = ' + '.join(f'({c}) * u (n+{r-1-i})' for i, c in enumerate(coeffs))
    defs = '\n'.join(f'  | {i} => {v}' for i, v in enumerate(init))
    Nexpr = f"10^{len(str(N))-1}" if N == 10 ** (len(str(N)) - 1) else str(N)
    ns = name
    os.makedirs(os.path.join(outdir, name), exist_ok=True)
    chunks = [(lo, min(chunk, K - lo)) for lo in range(0, K, chunk)]
    Mck = [1]
    for (lo, n) in chunks:
        m = Mck[-1]
        for (_, q, _) in steps[lo:lo + n]:
            m = math.lcm(m, q)
        Mck.append(m)
    ckdefs = '\n'.join(f'def M{j} : Nat := {m}' for j, m in enumerate(Mck))
    lv = ',\n    '.join(f'⟨{a}, {b}, {c}⟩' for a, b, c in steps)
    open(os.path.join(outdir, name, 'Cert.lean'), 'w').write(f"""import LrsSieve.SieveCRT
/-! Compact multi-prime certificate (with checkpoints) generated by lrs-sieve.
Recurrence u(n) = {' + '.join(f'({c})·u(n-{i+1})' for i, c in enumerate(coeffs))},
initial values {Lst(init)}; bound N = {Nexpr}; {K} steps, largest modulus {max(q for _, q, _ in steps)}.
-/
namespace {ns}
open LrsSieve
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def cfin : Nat := {cfin}

{ckdefs}

def cert : Cert where
  P := {Lst(dec['P'])}
  init := {Lst(init)}
  Q0 := {Lst(dec['Q'][:-1])}
  a := {dec['a']}
  b := {dec['b']}
  m := {dec['m']}
  fuel := {fuel}
  N := {Nexpr}
  levels := [
    {lv}]
  classes := [([], false)]
  zeros := {Lst(zeros)}

end {ns}
""")
    for j, (lo, n) in enumerate(chunks):
        levs = '\n'.join(f"theorem lev_{k} : levelOKW cert (cert.levels.getD {k} dfl) = true := by decide +kernel" for k in range(lo, lo + n))
        sts = '\n'.join(f"theorem st_{k} : stepOKG cert (cert.levels.getD {k} dfl) (LatG M{j} (cert.levels.drop {lo}) {k-lo}) (cfin % LatG M{j} (cert.levels.drop {lo}) {k-lo}) (cfin % LatG M{j} (cert.levels.drop {lo}) {k-lo+1}) = true := by decide +kernel" for k in range(lo, lo + n))
        lm = '\n'.join(f"  | {k - lo}, _ => exact lev_{k}" for k in range(lo, lo + n))
        sm = '\n'.join(f"  | {k - lo}, _ => exact st_{k}" for k in range(lo, lo + n))
        open(os.path.join(outdir, name, f'Chunk{j}.lean'), 'w').write(f"""import {ns}.Cert
namespace {ns}
open LrsSieve
set_option maxRecDepth 100000

theorem ck{j} : LatG M{j} (cert.levels.drop {lo}) {n} = M{j+1} := by decide +kernel

{levs}

{sts}

theorem levChunk{j} : ∀ k, {lo} ≤ k → k < {lo + n} → levelOKW cert (cert.levels.getD k dfl) = true := by
  intro k h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, k = {lo} + i := ⟨k - {lo}, by omega⟩
  match i, (by omega : i < {n}) with
{lm}
  | _+{n}, h => omega

theorem stChunk{j} : ∀ i, i < {n} → stepOKG cert (cert.levels.getD ({lo} + i) dfl) (LatG M{j} (cert.levels.drop {lo}) i)
    (cfin % LatG M{j} (cert.levels.drop {lo}) i) (cfin % LatG M{j} (cert.levels.drop {lo}) (i+1)) = true := by
  intro i hi
  match i, hi with
{sm}
  | _+{n}, h => omega

end {ns}
""")
    imports = '\n'.join(f'import {ns}.Chunk{j}' for j in range(len(chunks)))
    hms = ["theorem hM0 : LatG 1 cert.levels 0 = M0 := rfl"]
    for j, (lo, n) in enumerate(chunks):
        hms.append(f"theorem hM{j+1} : LatG 1 cert.levels {lo + n} = M{j+1} := ck_next cert.levels {lo} {n} M{j} M{j+1} hM{j} ck{j}")
    def cascade(fn_of_j):
        lines = ["  intro k hk"]
        for j, (lo, n) in enumerate(chunks):
            if j < len(chunks) - 1:
                lines.append(f"  if h{j} : k < {lo + n} then exact {fn_of_j(j, lo, n)} k (by omega) h{j} else")
            else:
                lines.append(f"  exact {fn_of_j(j, lo, n)} k (by omega) (by omega)")
        return '\n'.join(lines)
    concl = (f"∀ n, n < {Nexpr} → u n ≠ 0" if not zeros else f"∀ n, n < {Nexpr} → u n = 0 → n ∈ ({Lst(zeros)} : List Nat)")
    proof = (f"fun n h hz => by have := sound_closed1 cert hdr levs cfin {K} hK hst hend u u_rec u_init n h hz; simp [cert] at this"
             if not zeros else f"sound_closed1 cert hdr levs cfin {K} hK hst hend u u_rec u_init")
    J = len(chunks)
    open(os.path.join(outdir, name, 'Main.lean'), 'w').write(f"""{imports}
namespace {ns}
open LrsSieve
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem hdr : headerG cert 1 = true := by decide +kernel

theorem hK : {K} ≤ cert.levels.length := by decide +kernel

theorem levAll : ∀ k, k < cert.levels.length → levelOKW cert (cert.levels.getD k dfl) = true := by
  have hl : cert.levels.length = {K} := by decide +kernel
  rw [hl]
{cascade(lambda j, lo, n: f"levChunk{j}")}

theorem levs : ∀ lv ∈ cert.levels, levelOKW cert lv = true :=
  all_of_getD cert.levels dfl (levelOKW cert) levAll

{chr(10).join(hms)}

theorem hst : ∀ k, k < {K} → stepOKG cert (cert.levels.getD k dfl) (LatG 1 cert.levels k) (cfin % LatG 1 cert.levels k) (cfin % LatG 1 cert.levels (k+1)) = true := by
{cascade(lambda j, lo, n: f"(steps_from_chunk cert cert.levels cfin {lo} {n} M{j} hM{j} stChunk{j})")}

theorem hend : endOK cert (LatG 1 cert.levels {K}) (cfin % LatG 1 cert.levels {K}) = true := by
  rw [hM{J}]; decide +kernel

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
end {ns}
""")
    return dict(steps=K, chunks=J, zeros=zeros, fuel=fuel, cfin_bits=cfin.bit_length())
