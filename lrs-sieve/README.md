# lrs-sieve: Lean-checked "no zero below 2^B" certificates for linear recurrences

This is a small tool. It takes an integer linear recurrence and its initial values and does two things:

1. A Python script finds every possible zero `n < 2^B`, with `B = 64` by default.
2. The script writes a Lean 4 certificate. The Lean kernel checks it with standard axioms only: no `native_decide` and no Mathlib.

The checked statement is

```
∀ n, n < 2^B → u n ≠ 0          -- or: u n = 0 → n ∈ [listed zeros]
```

This holds for every sequence `u` that satisfies the recurrence with the given initial values.

*Polski skrót:* narzędzie dla rekurencji liniowej z członem `a·n` znajduje wszystkie zera poniżej 2^64, 2^128 lub 2^256 metodą sita p-adycznych cyfr. Wydaje też certyfikat Lean, który jądro Lean sprawdza w około minutę. To uogólnienie metody cyfr binarnych z dowodu „New Hard” na dowolne takie rekurencje.

## Scope

- **Supported recurrences.** The characteristic polynomial must have the root 1 with multiplicity exactly 2. Then the sequence can be written as `m·u(n) = a·n + b + w(n)`, where `Q(E) w = 0`, `P = (x-1)^2 Q` and `a ≠ 0`. Examples are the SKOLEM-tool "New Hard" order-six recurrence and its Frobenius-descent family `m + 65^c S(m+d)`.
- **What the result is.** It is a bounded result: it is not a solution of the Skolem problem, and it says nothing about `n ≥ 2^B`.
- **When the tool gives up.** It needs a small prime `p` for which the level chain below works. It searches the primes below 60 and reports failure if none works.
- **Larger bounds.** The Python sieve handles `B = 256` in seconds. In Lean, `B = 128` and `B = 256` are checked (New Hard: about 5.5 minutes and 2.2 GB for 128 bits; about 33 minutes and 4.2 GB for 256 bits, on two cores). Larger `B` should work the same way but has not been tested.

## Method

The method is a p-adic digit sieve, generalizing `BinaryOrbit.exact_digits`.

1. **Choose levels.** Pick a prime `p` and levels `(L_k, q_k)` with `X^{L_k} ≡ 1` in `(Z/q_k)[X]/(Q)`. Then `w(n) mod q_k` depends only on `n mod L_k`.
2. **Refine the candidate.** Suppose `u(n) = 0` and `n ≡ c (mod L_k)`. Then `a·n ≡ -(b + w(c)) (mod q_k)`, which fixes `n mod q_k`. Combining it with `n ≡ c (mod L_k)` fixes `n mod L_{k+1} = lcm(L_k, q_k)`.
3. **Follow each class.** Every residue class mod `L_0` therefore has one candidate, refined level by level. A class can end in three ways:
   - it **dies**, because the two congruences are incompatible;
   - it reaches `L ≥ 2^B` with a **candidate `≥ 2^B`**, so it has no zero below `2^B`;
   - it reaches `L ≥ 2^B` with a **candidate below `2^B`**, which is a genuine zero and goes into the zero list.

All of these steps are plain congruence arithmetic, so a computer can check them.

## The Lean part (`lean/LrsSieve`)

| File | Content |
|---|---|
| `Ops.lean` | Polynomials as shift operators: `ap A s n = Σ A[i]·s(n+i)`. Linearity; composition `ap (A*B) = A(E)∘B(E)`; commutation. |
| `Power.lean` | `xpow` computes `X^e mod (Q, q)` by square-and-multiply with structural recursion. `xpow_rep` proves the meaning: `q ∣ s(n+e) - ap R s n` for every solution `s` of `Q`. `period` derives the periodicity mod `q`. |
| `Sieve.lean` | The certificate format `Cert`, the `Bool` checker, and `sound` / `sound_of`: if the checker accepts, every zero below `N` is listed. |

The checker is proven sound once. For a concrete recurrence the kernel only evaluates the checker (`decide +kernel`). The generated certificate splits that work into one declaration per level and one per step of each residue class, using `walk_of_steps`. The kernel discards its cache between declarations, so memory stays bounded: 128-bit certificates fit in about 2.2 GB and 256-bit ones in about 4.2 GB.

## Usage

```
python3 python/lrs_sieve.py --coeffs 10,-19,532,-5267,8970,-4225 \
    --init 76,499,4134,37393,228720,1799543 --bits 64 \
    --lean lean/certs/NewHard64.lean --name NewHard64
./build.sh
```

`--coeffs c_1,…,c_r` means `u(n) = c_1 u(n-1) + … + c_r u(n-r)`.

## Bundled certificates (checked by `build.sh`)

| Certificate | Recurrence | Result | Kernel time |
|---|---|---|---|
| `NewHard256` | SKOLEM-tool "New Hard", order 6 | **no zero below 2^256** | ≈ 33 min, 4.2 GB |
| `NewHard128` | SKOLEM-tool "New Hard", order 6 | **no zero below 2^128** | ≈ 5.5 min, 2.2 GB |
| `NewHard64` | the same | no zero below 2^64 | ≈ 1 min |
| `Fam1_0` | family member `m + 65·S(m)` | no zero below 2^64 | ≈ 1 min |
| `Planted195` | family member shifted to vanish at 195 | the only zero below 2^64 is 195 | ≈ 1 min |
| `Order3` | `u(n) = n − 7 + 3·2^n` | the only zero below 2^64 is 1 | ≈ 5 s |
| `Survey8_128` | order-6 sequence (8)/(13) of the 2026 Skolem/Positivity survey | **no zero below 2^128** | ≈ 6 min |
| `Survey8_64` | the same | no zero below 2^64 | ≈ 1.4 min |

`build.sh` checks all eight in about 53 minutes; without `NewHard256` it takes about 17.

All `main` theorems depend only on `[propext, Classical.choice, Quot.sound]`.

The Python tests (`python/test_sieve.py`) compare the sieve with brute force. They cover New Hard, the family members, planted zeros, and 133 random recurrences. On these the reported zero lists are exactly the brute-force zeros.

## Why this may matter for software verification

- **Loop safety as a zero question.** For a linear loop `x := A·x`, asking whether some linear function of the state ever hits zero, for example a guard or an error state, is exactly a zero question for a recurrence.
- **Where bounded model checking stops.** A bounded model checker unrolls the loop a few thousand times.
- **What this certificate covers.** It covers every 64-bit iteration count at once. An independent checker, the Lean kernel, can re-check it in about a minute.
- **The limitation.** The tool currently handles only recurrences with a linear term.

## Prior work and honesty note

p-adic arguments for zeros of linear recurrences are classical: Skolem, Mahler and Lech; Strassmann's theorem; and the p-adic steps inside the SKOLEM tool. The specific contribution here is engineering:

- a reflective, kernel-checked certificate format, with soundness proven once;
- the generic "digit sieve" for recurrences with a linear term.

We have not done a literature search that would justify calling this new. Please check before citing it as such.

## A survey instance (open in the survey, now solved)

Bacik, Karimov, Luca, Nieuwveld, Ouaknine, Purser and Worrell, *A Survey of the Skolem and Positivity Problems for Linear Recurrence Sequences* (26 July 2026), equations (8) and (13), list as central open problem 2 the order-six sequence

```
u(n) = 2(-4+7i)^n + 2(-4-7i)^n + 4(8+i)^n + 4(8-i)^n + n
     = 12, 49, 374, 6003, 21520, 150773, ...
```

It has the same recurrence as New Hard and different initial values. It has zeros modulo every m >= 2 (their Proposition 53), so no modular certificate exists. The survey certifies zero-freeness up to 10^1000 with the SKOLEM tool's p-adic method (17-adic zeros); the survey lists the unbounded question as open.

**Status update: this sequence is solved.** Tornado guy (GitHub: TORNADOG69) gave an elementary proof that it never vanishes (11 December 2026, aiXiv 2612.03712, DOI 10.5281/zenodo.25076696), and Michał Machura formalized it in Lean 4 (`FormerHard6.lean` on the `main` branch of this repository, theorem `Orbital.order6_no_zero`, standard axioms only). The bounded certificates below were made before this was noticed; they only test the tool on this sequence and add nothing to that full proof.

Here the 29-adic digit sieve (p = 29, L0 = 14; all 14 residue classes survive every level and end above the bound) gives a kernel-checked certificate:

```
python3 python/lrs_sieve.py --coeffs 10,-19,532,-5267,8970,-4225 \
    --init 12,49,374,6003,21520,150773 --bits 128 \
    --lean lean/certs/Survey8_128.lean --name Survey8_128
```

`Survey8_128.main : ∀ n, n < 2^128 → u n ≠ 0`, axioms `[propext, Classical.choice, Quot.sound]`, Lean 4.34.1, 5 min 54 s on a 2-core cloud machine (18 December 2026). The Python sieve also reports no zero below 2^256 (about 2 s). This is a bounded result, far below the survey's numerical 10^1000; its point is independent checking by a proof-assistant kernel.

## Multi-prime certificates: New Hard has no zero below 10^10000 (Lean-checked)

`LrsSieve/SieveCRT.lean` generalizes the checker. Each step may use any prime or prime power `q` and any period `L` that divides the current modulus. It needs only the sequence `w` itself to be `L`-periodic mod `q`, which it checks on `deg Q` consecutive values. Step by step, the Chinese remainder theorem pins a zero to a single residue.

This is the local-zero pinning of [skolem-2520 PR #12](https://github.com/TORNADOG69/skolem-2520/pull/12), now with a kernel-checked certificate.

- **Compact certificates.** One certificate stores only the final candidate and moduli at checkpoints. `python/crt_sieve.py` (`certify_ck`) writes it as modules that build in parallel.
- **New Hard, below 10^1000.** `split/NewHardE1000c`: 274 steps, checked in about 1 min.
- **New Hard, below 10^10000.** `split/NewHardE10000`: 2564 steps over primes up to 2·10^5. It is checked in about 28 min on 2 cores. `main : ∀ n, n < 10^10000 → u n ≠ 0`, standard axioms only. Rebuild with `./build_split.sh NewHardE10000`.

PR #12's unformalized bound, 10^4341328, is far larger. What is new here is the kernel check.

- **The survey's order-6 sequence (above, now solved), below 10^10000.** The same method gives `split/SurveyE1000c` (`∀ n, n < 10^1000 → u n ≠ 0`, 249 steps, 1 min 19 s) and `split/SurveyE10000` (`∀ n, n < 10^10000 → u n ≠ 0`, 2564 steps, 34 min on 2 cores), both with standard axioms only, Lean 4.34.1, 18 December 2026. The survey certifies 10^1000 numerically with the SKOLEM tool; this is ten times as many digits, checked by the Lean kernel. These bounded results are tool tests only: the sequence is fully solved by `FormerHard6.lean` (see above).

## Benchmark: the 4851-sequence family

`benchmark/` runs the tool on 4851 sequences of the form `u(n) = n + 2Re(c z^n) + 2Re(d w^n)`.

- **Where the family comes from.** It was constructed in the public repository [TORNADOG69/skolem-2520](https://github.com/TORNADOG69/skolem-2520), in pull requests #14 and #18, on the model of the SKOLEM tool's "New Hard" example. Its author states that these are *constructed* sequences, not independently posed open problems.
- **Prior results on it.** PR #18 proves 2278 of them zero-free for **all** `n`, with p-adic anchor certificates checked by Python, and leaves 2207 open.
- **The DOAM classification.** DOAM Engine 1.1 re-derived the same list and classified it as 1758 certified, 366 with a zero, and 2727 unknown.
- **What lrs-sieve adds.** Lean-kernel-checked certificates that exclude zeros below `2^64`, for every sequence of the family. The bound is finite, so this does not settle the open cases for all `n`.

- `dataset_doam4851.py` rebuilds the list and checks it against DOAM's records.
- `run_shard.py` sieves the sequences and writes and checks the Lean certificates.
- `aggregate.py` summarizes the results.

The GitHub Actions workflow `.github/workflows/lrs-sieve-benchmark.yml` runs everything in 48 parallel jobs. It is free on a public repository.

## License

Apache-2.0, see `LICENSE` and `NOTICE`.

## Attribution

- **Michał Machura** (independent researcher) asked for this tool on 18 December 2026, in a conversation about the usefulness of the "New Hard" proof.
- **The binary digit method** comes from his repository work, developed with ChatGPT: `BinaryOrbit.exact_digits`, `predict`, `ret` in `skolem-order6-lean` / `doam-engine`. The underlying idea, that a zero is pinned to one local zero at every prime, was posted first in [skolem-2520 PR #12](https://github.com/TORNADOG69/skolem-2520/pull/12) on 12 Dec 2026. lrs-sieve is a Lean-certified, general-recurrence version of that idea.
- **Claude (Anthropic, Opus 5.5)** carried out:
  - the generalization to arbitrary primes and recurrences;
  - the Python tool;
  - the Lean checker and its soundness proof;
  - the tests.

  This was interactive work, not an unattended agent.

Related publication: aiXiv:2612.07002, the Lean formalization of the Baker-conditional result for New Hard.

Prior work on New Hard is in the same repository:

- [skolem-2520 PR #29](https://github.com/TORNADOG69/skolem-2520/pull/29) gives the same conditional statement without Lean.
- [PR #12](https://github.com/TORNADOG69/skolem-2520/pull/12) reports a computer check that there is no zero below 10^4341328.

The Lean bounds here, `2^128` and `2^257`, are far smaller than that, but they are kernel-checked.
