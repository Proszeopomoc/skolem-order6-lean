# Relation to Prior Work and Distinctive Features of DOAM

The Discrete Orbital Axis Method (DOAM) was developed as part of an investigation into whether concepts inspired by orbital mechanics could be applied to integer linear recurrence sequences, particularly to difficult instances of the Skolem problem.

Geometric interpretations of linear dynamical systems are not new. Earlier contributions include the orbit problem studied by Kannan and Lipton, subspace reachability investigated by Chonev, Ouaknine and Worrell, and Samuel Everett's 2024 work, *Deciding Subspace Reachability Problems with Application to Skolem's Problem* (arXiv:2410.06528).

While Everett's approach employs projective geometry, rotations, scaling and asymptotic orbital behavior, DOAM investigates a complementary direction based on:

- Exact discrete orbital coordinates.
- Integer-valued orbital transition operators.
- Modular synchronization of orbital axes.
- Adaptive p-adic divisibility lifting.
- Construction of exact nonvanishing certificates without evaluating the full recurrence term.

The reference sixth-order sequence considered in this work contains four dominant complex characteristic roots with identical absolute value, making approaches based on a single dominant real root inapplicable.

The successful DOAM reconstruction combines modular arithmetic with an orbital representation and yields a complete proof of nonvanishing, formally verified in Lean 4.35.0.

The underlying mod-48 and 23-adic mechanism was already established in the elementary proof published on December 11, 2026. Consequently, DOAM does not claim priority over that arithmetic result.

The distinctive research direction lies in organizing these mathematical mechanisms within a unified orbital framework inspired by celestial mechanics.

Preliminary computational benchmarks indicate that shared orbital structures can reduce redundant computations across families of recurrence sequences. However, an intrinsic mathematical advantage over existing p-adic methods has not yet been established.

The next research objective is to combine real orbital geometry, angular relationships, orbital velocities and modular synchronization to investigate recurrence sequences that remain unresolved by existing arithmetic approaches.

Potential connections with Keplerian orbital relationships constitute a research hypothesis rather than an established component of the formal proof.

**References**

Samuel Everett (2024): https://arxiv.org/abs/2410.06528

Earlier elementary proof (2026): https://aixiv.online/abs/2612.03712

DOAM formalization (2026): https://aixiv.online/abs/2612.04401

Lean 4 source code: https://github.com/Proszeopomoc/skolem-order6-lean
