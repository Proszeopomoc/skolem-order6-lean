# A Lean 4 formalization of a specific zero-free order-six Skolem sequence

Author: Michał Machura (independent researcher). AI-assisted reconstruction and formalization with ChatGPT; prior elementary arithmetic proof by Tornado guy (GitHub: TORNADOG69; 11 December 2026), DOI 10.5281/zenodo.25076696. This is a formal verification of that specific instance, not a claim of independent priority or general order-six decidability.

Equation (13), Section 8.3 of Bacik et al., *A Survey of the Skolem and Positivity Problems for Linear Recurrence Sequences* (2026): u(n)=8 Re((8+i)^n)+4 Re((-4+7i)^n)+n. Initial values: 12, 49, 374, 6003, 21520, 150773. Result: no zero at any natural index.

## Reproduce

Install Lean 4.35.0 and run from this directory:

```sh
lean FormerHard6.lean
```

No mathlib required. The source imports Lean only. Expected: exit code 0; both final theorems depend on propext, Classical.choice, Quot.sound only. See LEAN_VERIFICATION.txt. Source SHA-256: 70d1cb689ca1f7f44b3f9214b819e36c138cdca6af73edddd952ade1f5d25851.

- FormerHard6.lean: checked formal source, including recurrence uniqueness.
- paper.tex: English mathematical note.
- LEAN_VERIFICATION.txt: local execution record.
- process.md: AI disclosure and verification boundary.

Prior proof: https://aixiv.online/abs/2612.03712
Survey: https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26abs.html

The proof was locally compiled on 13 December 2026. Independent reproduction is welcome.

## License

Copyright 2026 Michał Machura. Licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE).
