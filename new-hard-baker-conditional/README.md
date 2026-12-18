# Baker's explicit abc conjecture implies that New Hard has no zeros (Lean 4)

Author: Michał Machura (independent researcher). Developed in interactive
conversations with AI assistants (ChatGPT, Claude); see process.md.
Published: aiXiv:2612.07002, https://aixiv.online/abs/2612.07002 (18 Dec 2026, CC BY 4.0, AI label ai-derived).

Chronology (GitHub server timestamps, UTC; details in paper.pdf, version 3):
- 12 Dec: TORNADOG69/skolem-2520 PR #12 pins a zero to one local zero per prime
  (the 2-adic case is our digit lemma) and checks no zero below 10^4341328.
- 13 Dec 15:45: the author's Lean reduction "zero => coprime triple with
  c^9 > rad(abc)^10" (HardABCBridge, with a Mathlib radical adapter) passes CI
  (doam-engine run 49129657622). This is the core of BakerConditional here.
- 14 Dec: skolem-2520 PR #27 (similar abc reduction, not formalized) and PR #29
  (Baker's explicit abc + Robin => no zeros, not formalized).
- 17 Dec: Baker/Robin step enters the author's work (with Claude), then the
  Lean files of this folder; 18 Dec: aiXiv:2612.07002 v1, v2, v3.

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

Files in src/: ZeroPhase, OrbitFormula, BinaryOrbit and the Abc*.lean chain
come from the author's research repository (Abc*.lean: namespace renamed
GlobalSeparation -> AbcSide only, to avoid a name clash). LowerBound257,
BakerConditional and DescentStep were written in this work. ZeroPhase uses
native_decide for its own theorems; the results above do not depend on them.

## Cite

    M. Machura, Baker's explicit abc conjecture implies that the SKOLEM-tool
    'New Hard' order-six recurrence has no zeros: a Lean 4 formalization,
    aiXiv:2612.07002 (2026). https://aixiv.online/abs/2612.07002
