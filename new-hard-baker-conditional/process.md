# AI process and verification (New Hard, Baker-conditional)

Working mode: interactive conversations between the author and AI assistants.
No autonomous agent was run unattended; computations, Lean builds and
repository commits were carried out by the assistant at the author's request
inside the conversation.

- Author (Michał Machura): chose the target, directed the research, proposed
  the orbital viewpoint and lines of attack, checked and approved results.
- ChatGPT (OpenAI), earlier sessions recorded in the author's research
  repository: orbital/Gaussian formulation, the zero triple
  k^2 + w^2 = 13^n N(D) and its radical bound, the abc bridge in Lean
  (HardABCBridge), the binary digit argument (BinaryOrbit.exact_digits).
- Claude (Anthropic), 17-18 December 2026: suggested applying Baker's
  explicit abc conjecture with Robin's bound to the existing triple; wrote
  LowerBound257.lean, BakerConditional.lean, DescentStep.lean; ran builds;
  checked recent preprints (arXiv:2612.25347, arXiv:2612.20482: neither
  treats this instance); drafted paper.tex.

Verification: Lean kernel (build.sh, axioms printed); the implication from
Baker's conjecture to the formalized hypothesis was checked numerically
(mpmath, 60 digits) and is a short paper argument. No external peer review
is claimed. Negative results along the way (recorded in the research
repository): Schanuel-based methods give nothing new for this instance;
tower-type explicit abc constants cannot reach the computable range.

Code: branch `new-hard-baker-conditional` of https://github.com/Proszeopomoc/skolem-order6-lean, folder `new-hard-baker-conditional/`.
Published: aiXiv:2612.07002, https://aixiv.online/abs/2612.07002 (18 Dec 2026, CC BY 4.0, AI label ai-derived).
