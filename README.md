# Converse of Wolstenholme's Theorem: Prime-Power Reductions and All-Prime-Power Family Elimination for Cofactors 2 <= m <= 140

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/wolstenholme-converse-prime-powers
- **Repository:** https://github.com/mathdiscoveries/wolstenholme-converse-prime-powers
- **License:** Apache-2.0
- **Coverage:** 44 of 44 compared theorems in Lean 4 (43 unconditional, 1 conditional on the atomic search hypothesis `WolstenholmePrimesBelowHyp`); the empirical search on `(1, 2 x 10^13]` remains outside Lean under `external_compute_scale` (see `WolstenholmeConversePrimePowers/BARRIERS.md`).

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Joseph Wolstenholme**, *"On certain properties of prime numbers"* (`Quart. J. Pure Appl. Math. 5 (1862), 35-39`) — Classical theorem w(p) ≡ 1 (mod p^3) for every prime p >= 5; independently proved inside the Lean 4 kernel as wolstenholme via the elementary Lemma A proof.
- **Richard J. McIntosh**, *"On the converse of Wolstenholme's Theorem"* ([doi:10.4064/aa-71-4-381-389](https://doi.org/10.4064/aa-71-4-381-389)) — Formulates the converse conditions modulo n, n^2, and n^3 and states the prime-square equivalence modulo p^6 (p. 387), independently proved in the kernel as passesC_sq_three_iff.
- **Vilmar Trevisan, Kenneth E. Weber**, *"Testing the converse of Wolstenholme's theorem"* ([doi:10.21711/231766362001/rmc2116](https://doi.org/10.21711/231766362001/rmc2116)) — Eliminates even integers (Theorem 1), powers of 3 (Theorem 2), and prime powers via congruence reductions; independently proved in the kernel by not_passesC_of_even, w_three_pow_modEq (modulo 243), not_passesC_three_pow, and w_pow_modEq_six (modulo p^6).
- **Romeo Meštrović**, *"Wolstenholme's theorem: Its generalizations and extensions in the last hundred and fifty years (1862-2012)"* ([arXiv:1111.3057](https://arxiv.org/abs/1111.3057)) — Surveys Jacobsthal's congruence (37), Ljunggren's congruence (36), and Sun-Davis Lemma 3.2; lemmaA, w_mul_pow_modEq_cube, and lemmaA_three independently prove the (2m, m) specialization, its mod p^3 iteration, and the sharper p = 3 step modulo 3^(3a - 1) in Lean.
- **Jonathan Sondow**, *"Extending Babbage's (non-)primality tests"* ([arXiv:1812.07650](https://arxiv.org/abs/1812.07650)) — Proves Theorem 5 that even integers fail modulo n^2; independently proved in the kernel via w_mod_four_ne_one and not_passesC_of_even.
- **Andrew R. Booker, Shehzad Hathi, Michael J. Mossinghoff, Timothy S. Trudgian**, *"Wolstenholme and Vandiver primes"* ([arXiv:2101.11157](https://arxiv.org/abs/2101.11157), [doi:10.1007/s11139-021-00438-3](https://doi.org/10.1007/s11139-021-00438-3)) — Theorem 1.1 proves that 16843 and 2124679 are the only Wolstenholme primes below 10^11 (arXiv:2101.11157), supplying the external search input parameterized as the atomic Prop structure WolstenholmePrimesBelowHyp [16843, 2124679] B in corollary2.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
