# Baker's explicit abc conjecture implies that New Hard has no zeros (Lean 4)

Author: Michał Machura (independent researcher). Developed in interactive
conversations with AI assistants (ChatGPT, Claude); see process.md.
Published: aiXiv:2612.07002, https://aixiv.online/abs/2612.07002 (18 Dec 2026, CC BY 4.0, AI label ai-derived).

This is a CONDITIONAL result about one specific sequence, not a solution of
the Skolem problem at order six.

Target: SKOLEM tool "New Hard" order six (https://skolem.mpi-sws.org/),
u(n) = n + 68 Re((8+i)^n) + 2 Re((4+i)(-4+7i)^n),
initial values 76, 499, 4134, 37393, 228720, 1799543.

Results (Lean 4.34.1, no Mathlib, standard axioms only):
- LowerBound257.no_zero_below: u(n) ≠ 0 for all n < 2^257 (unconditional;
  kernel evaluation of binary candidate digits, no native_decide).
- BakerConditional.no_zero_of_abc: if every coprime a+b=c with c ≥ 4^(2^257)
  satisfies c^9 < rad(abc)^10, then u(n) ≠ 0 for all n. The radical enters
  through the explicit interface RadicalLaws (a hypothesis, not an axiom).
- Paper argument (not formalized, uses Robin's bound on ω): Baker's explicit
  abc conjecture implies that hypothesis. See paper.pdf, Section 4.

## Reproduce

    cd new-hard-baker-conditional
    bash build.sh          # Lean 4.34.1 on PATH; about 70 s

Expected: every module PASS, and
'LowerBound257.no_zero_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'BakerConditional.no_zero_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
'BakerConditional.is_new_hard' does not depend on any axioms

## Conclusion (22 December 2026)

For the SKOLEM-tool "New Hard" order-six recurrence we prove in Lean 4,
without Mathlib:

1. Unconditionally, u(n) ≠ 0 for all n < 10^10000 (multi-prime certificate
   `NewHardE10000`, branch `tool/lrs-sieve`, folder `lrs-sieve/lean/split/`;
   kernel-checked, standard axioms only). The aiXiv paper 2612.07002 states the
   earlier bound 2^257 (`LowerBound257` here).
2. Conditionally: if every coprime triple a + b = c with c ≥ 4^(2^257)
   satisfies c^9 < rad(abc)^10, then u(n) ≠ 0 for all n
   (`BakerConditional.no_zero_of_abc`).
3. Barrier: every prime p < 1000 divides some term, so no congruence modulo
   such a prime excludes a zero (`NewHardBarrier.barrier`).

Hypothesis 2 follows from Baker's explicit abc conjecture by a paper argument
(Robin's bound), not formalized. Whether New Hard has a zero remains
unconditionally open.

## Modular barrier (added 22 December 2026)

src/NewHardBarrier.lean proves `NewHardBarrier.barrier`: for every sequence
with the New Hard initial values and recurrence, and every prime p < 1000
(168 primes, counted in Lean), some term u(n) is divisible by p (largest
witness n = 3398, for p = 757). So no congruence modulo a prime below 1000
can exclude a zero; this is why the result above needs an input beyond
modular arithmetic (the abc hypothesis). Axioms: [propext, Quot.sound].
The statement for every modulus m (via the unique local zero at each
prime, TORNADOG69/skolem-2520 PR #12) is not formalized here.

Files in src/: ZeroPhase, OrbitFormula, BinaryOrbit and the Abc*.lean chain
come from the author's research repository (Abc*.lean: namespace renamed
GlobalSeparation -> AbcSide only, to avoid a name clash). LowerBound257,
BakerConditional and DescentStep were written in this work. ZeroPhase uses
native_decide for its own theorems; the results above do not depend on them.

## Cite

    M. Machura, Baker's explicit abc conjecture implies that the SKOLEM-tool
    'New Hard' order-six recurrence has no zeros: a Lean 4 formalization,
    aiXiv:2612.07002 (2026). https://aixiv.online/abs/2612.07002
