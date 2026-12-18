# Beat reduction: 40 UNKNOWN instances of DOAM-4851 solved

Every instance has the form u(n) = n + 2Re(c z^n) + 2Re(d w^n) with Gaussian integers and |z| = |w| = R.
In 40 of the 2727 instances that DOAM 1.1 leaves UNKNOWN, the two amplitudes are equal: |c| = |d| = A.

**Claim.** None of these 40 sequences has a zero, for any n >= 0.

## Proof

1. *Beats (sum to product).* Put a = c z^n/(A R^n), b = d w^n/(A R^n), so |a| = |b| = 1 and
   u(n) = n + 2 A R^n (Re a + Re b). The identity cos X + cos Y = 2 cos((X+Y)/2) cos((X-Y)/2) becomes
   |Re a + Re b| = |1 + ab| * |1 + a conj(b)| / 2.
   If u(n) = 0 with n >= 1, then |1 + ab| * |1 + a conj(b)| = n/(A R^n). Each factor is at most 2,
   so one of them is at most sqrt(n/(A R^n)).
2. *One circle each.* ab = k1 g1^n with g1 = zw/R^2, k1 = cd/A^2, and a conj(b) = k2 g2^n with
   g2 = z conj(w)/R^2, k2 = c conj(d)/A^2. All lie in Q(i) on the unit circle. g1 and g2 are not roots of unity:
   their minimal polynomials have leading coefficient > 1 (equivalently, the relation matrix of z/conj(z) and
   w/conj(w) has nonzero determinant). If 1 + k g^n = 0 exactly, then u(n) = n != 0.
3. *Baker (Matveev).* |1 + k g^n| = |(-k) g^n - 1| >= exp(-C (1 + log 2n)) with an explicit C from Matveev's theorem
   (two forms used: Theorem 2.1 with three logarithms g, -k, -1, D = chi = 2; and the two-factor form
   log|L| > -3*30^(t+4)(t+1)^5.5 D^2 (1 + log D)(1 + log tB) A1...At). Against the exponential upper bound from step 1
   this is impossible for n > N0. The larger of the two gives N0 <= 2.2e15 for every instance (per-instance values below).
4. *Finite part.* lrs-sieve multi-prime certificates prove u(n) != 0 for all n < 10^30, checked by the Lean 4.34.1 kernel
   (`decide +kernel`, axioms propext, Classical.choice, Quot.sound only). 10^30 > N0 with 14 orders of margin.

Steps 1 and 2 are elementary; step 3 cites a published theorem and is not formalized in Lean; step 4 is kernel-checked.

## Checks
- Identity in step 1 checked numerically (80 digits) for all 40 instances.
- Direct exact search: no zero below 3000 for all 40.
- Sanity: all 165 equal-amplitude ZERO instances have their zero at n = 0, consistent with the argument.
- The sum-to-product split was not found in TORNADOG69/skolem-2520 (main and all 35 PR heads) nor in DOAM's criterion
  (which is p-adic). The trick itself is classical; its use for this family appears to be new.

## Origin
Found in a conversation between Michał Machura and Claude (AI): his picture of the sequence as two interfering waves
led to the beat (equal amplitude) case; the reduction, constants and certificates were worked out by Claude.

| id | z | w | c | d | N0 | Lean < 10^30 |
|---|---|---|---|---|---|---|
| 352 | -8+1i | -7+4i | 2+2i | 2+2i | 2.18e+15 | PASS |
| 418 | -8+1i | -7+4i | 2-2i | 2-2i | 2.18e+15 | PASS |
| 793 | -9+2i | -7+6i | 2+2i | 2+2i | 2.05e+15 | PASS |
| 859 | -9+2i | -7+6i | 2-2i | 2-2i | 2.05e+15 | PASS |
| 959 | -12+1i | -9+8i | -3+0i | 0+3i | 1.96e+15 | PASS |
| 1064 | -12+1i | -9+8i | 3+0i | 0+3i | 1.96e+15 | PASS |
| 1580 | -13+4i | -11+8i | 0+1i | -1+0i | 2.00e+15 | PASS |
| 1581 | -13+4i | -11+8i | 0+1i | 1+0i | 2.00e+15 | PASS |
| 1808 | -14+3i | -13+6i | -4+0i | -4+0i | 2.02e+15 | PASS |
| 1962 | -14+3i | -13+6i | 4+0i | 4+0i | 2.02e+15 | PASS |
| 2205 | -14+5i | -11+10i | -6+0i | -6+0i | 1.68e+15 | PASS |
| 2293 | -14+5i | -11+10i | -2+0i | -2+0i | 1.68e+15 | PASS |
| 2302 | -14+5i | -11+10i | -2+0i | 0+2i | 1.68e+15 | PASS |
| 2359 | -14+5i | -11+10i | 2+0i | 2+0i | 1.68e+15 | PASS |
| 2365 | -14+5i | -11+10i | 2+0i | 0+2i | 1.68e+15 | PASS |
| 2447 | -14+5i | -11+10i | 6+0i | 6+0i | 1.68e+15 | PASS |
| 2482 | -14+5i | -11+10i | 0+2i | -2+0i | 1.68e+15 | PASS |
| 2485 | -14+5i | -11+10i | 0+2i | 2+0i | 1.68e+15 | PASS |
| 2560 | -14+5i | -11+10i | 2+2i | 2-2i | 1.68e+15 | PASS |
| 2623 | -14+5i | -11+10i | 2-2i | 2-2i | 1.68e+15 | PASS |
| 2998 | -16+3i | -12+11i | 2+2i | 2+2i | 2.06e+15 | PASS |
| 3064 | -16+3i | -12+11i | 2-2i | 2-2i | 2.06e+15 | PASS |
| 3528 | -18+1i | -17+6i | -6+0i | -6+0i | 1.60e+15 | PASS |
| 3616 | -18+1i | -17+6i | -2+0i | -2+0i | 1.60e+15 | PASS |
| 3625 | -18+1i | -17+6i | -2+0i | 0+2i | 1.60e+15 | PASS |
| 3682 | -18+1i | -17+6i | 2+0i | 2+0i | 1.60e+15 | PASS |
| 3688 | -18+1i | -17+6i | 2+0i | 0+2i | 1.60e+15 | PASS |
| 3770 | -18+1i | -17+6i | 6+0i | 6+0i | 1.60e+15 | PASS |
| 3805 | -18+1i | -17+6i | 0+2i | -2+0i | 1.60e+15 | PASS |
| 3808 | -18+1i | -17+6i | 0+2i | 2+0i | 1.60e+15 | PASS |
| 3883 | -18+1i | -17+6i | 2+2i | 2-2i | 1.60e+15 | PASS |
| 3943 | -18+1i | -17+6i | 2-2i | 2+2i | 1.60e+15 | PASS |
| 3946 | -18+1i | -17+6i | 2-2i | 2-2i | 1.60e+15 | PASS |
| 4226 | -19+2i | -14+13i | 0+1i | -1+0i | 2.11e+15 | PASS |
| 4227 | -19+2i | -14+13i | 0+1i | 1+0i | 2.11e+15 | PASS |
| 4507 | -19+4i | -16+11i | -2+0i | 0+2i | 1.63e+15 | PASS |
| 4570 | -19+4i | -16+11i | 2+0i | 0+2i | 1.63e+15 | PASS |
| 4687 | -19+4i | -16+11i | 0+2i | -2+0i | 1.63e+15 | PASS |
| 4690 | -19+4i | -16+11i | 0+2i | 2+0i | 1.63e+15 | PASS |
| 4762 | -19+4i | -16+11i | 2+2i | 2+2i | 1.63e+15 | PASS |

## Update (18 Dec 2026, evening): order 5, reduction, full Lean statements

- `BeatCore.lean` (also `lean/LrsSieve/BeatCore.lean`): beat identity, zero → beat norms, and
  `wave_no_zero_sharp`; Lean 4 core only, standard axioms.
- `reduce.py`: Matveev bound N0 plus a reduction (best approximations of the rotation angle) to N1.
  Order 6 (the 40 above): N0 ≤ 2.2e15, N1 between 38 and 55.
- `order6_full/`: the 40 sieve certificates extended by `Full.full`: u = closed form (kernel-checked),
  and given the beat inequalities from 10^30 on, u has no zero.
- `order5/`: 6,732 order-five sequences a·rho^n + 2Re(c z^n) + 2Re(d w^n) with |c| = |d|
  (11 root pairs, rho in {1,2,3}, a in {1,-1,2,-3}, 51 equal-norm coefficient pairs).
  N0 ≤ 4.7e15, N1 between 23 and 84. 6,632 have no zero; 100 have exactly one zero (n = 0: 66, n = 1: 33, n = 2: 1).
  Each file proves the finite part n < N1 by `decide +kernel` and the full statement given the beat
  inequalities from N1 on. All 6,732 checked (`lean5_results.txt`).
- `paper/beat_skolem.pdf`: write-up.
- Not formalized: Matveev's theorem and the numerical reduction (mpmath, 150 digits); they are the
  hypotheses h1, h2 of each `full` theorem.
