# New Hard: the local-global reformulation (note, 22 December 2026)

Status: reformulation and observation, not a new theorem.

By TORNADOG69/skolem-2520, PR #12, the index map is a dilation at each prime,
so given the residues at smaller primes there is exactly one local zero z_p
at p, and any zero n >= 64 is pinned to one residue class.
For p < 1000 the existence of a term divisible by p is checked in Lean
(src/NewHardBarrier.lean). So no congruence modulo such a prime can exclude
a zero; the obstruction is not local.

Let c_P be the least natural number congruent to z_p modulo p^{k_p} for all
primes p <= P (Chinese remainder theorem, with the precisions used in PR #12).

- If u has a zero n, then c_P = n for all large P: the sequence c_P stabilises.
- If c_P is unbounded, u has no zero.

Hence: u has a zero  <=>  c_P eventually stops growing.

Numerically c_P keeps growing (PR #12: about 4.3 * 10^5 digits with primes
below 10^6 and about 4.3 * 10^6 digits with primes below 10^7). Proving that
it grows without bound is equivalent to showing that the local zeros do not
glue to a natural number, a p-adic transcendence question (p-adic linear
forms in logarithms, Kunrui Yu), with the same logarithmic loss as the
archimedean route. The survey of Bacik et al. (2026) notes that the
local-global principle fails for non-simple sequences of this kind; New Hard
sits exactly where it fails.
