# Claims outside the Lean kernel, with their barriers

Every theorem stated in `Challenge.lean` is proved in the library re-exported by `Solution.lean`
in pure-kernel Lean 4 (no `sorry` outside the `Challenge.lean` statement file, no `native_decide`,
axioms within `propext`, `Classical.choice`, `Quot.sound`). One theorem takes a hypothesis,
and one claim of the finding has no Lean statement. Each is listed here with its barrier.

## 1. Corollary 2 rests on one literature input

`corollary2 (H : WolstenholmePrimesBelowHyp [16843, 2124679] B)`: every composite prime power
`p ^ k` with `p < B` fails `(C_3)`, and passes `(C_2)` iff `k = 2` and
`p ∈ {16843, 2124679}`. The finding's Corollary 2 is the case `B = 10 ^ 11`.

- **Hypothesis:** `WolstenholmePrimesBelowHyp S B`: every prime `5 ≤ p < B` with
  `w p ≡ 1 (mod p ^ 4)` lies in the list `S`. At `S = [16843, 2124679]`, `B = 10 ^ 11` this
  is Booker, Hathi, Mossinghoff, and Trudgian, *The Ramanujan Journal* 58 (2022), 913–941
  (`doi:10.1007/s11139-021-00438-3`, `arXiv:2101.11157`), Theorem 1.1.
- **Why `S` and `B` are parameters:** the gate asks for a kernel witness of every
  hypothesis, and for a positive and a negative test of every parameterised definition.
  At `B = 10 ^ 11` the witness would be the literature search itself. With the parameters,
  the theorem is the same at `B = 10 ^ 11`, and both tests are kernel theorems:
  - `Sanity.wolstenholmePrimesBelowHyp_17`: the hypothesis holds at `B = 17`, since no
    `5 ≤ p < 17` has `w p ≡ 1 (mod p ^ 4)`.
  - `Sanity.not_wolstenholmePrimesBelowHyp_nil_16844`: with the empty list it fails at
    `B = 16844`, because `16843` is a Wolstenholme prime.
- **Barrier:** `external_compute_scale` (also `external_literature_not_in_mathlib`). The
  statement is a search over every prime below `10 ^ 11` (about `4 · 10 ^ 9` primes), each
  needing `w p mod p ^ 4`. The kernel evaluation of one such residue at `p = 2124679`
  (`PrimeCertLarge`, 62 chunks) already peaks near 19 GiB of memory.
- **Not inside the hypothesis:** Lemma A, the chain `w (p ^ k) ≡ w p (mod p ^ 6)`, the
  `p = 2` and `p = 3` cases, and the residues of `w p` modulo `p ^ 4` and `p ^ 5` at `16843`
  and `2124679`. All are proved in Lean and used alongside the hypothesis.

## 2. The empirical search execution to `2 × 10 ^ 13` has no Lean statement

The mathematical core of the search prefilter (`prefilter_exhaustiveness` in `Prefilter.lean`,
covering oddness of composite `(C_1)` solutions, `w(n) ≡ 1 (mod rad(n))`, the base-`p`
Kummer/Lucas no-carry digit condition `2d < p` and `∏ C(2d, d) ≡ 2 (mod p)`, and both the
largest-prime Branch L/S and smallest-prime `q`-rough enumeration partitions) is proved
unconditionally in pure-kernel Lean 4 alongside `w_two_mul_mod_four`.

Only the empirical search execution itself (`t3a`, independently re-closed row for row by `t3b`,
subsuming `t1b` on `(1, 10 ^ 11]`) lies outside Lean: two independent C/Python programs over
every integer in `(1, 2 × 10 ^ 13]`, establishing that on `(1, 2 × 10 ^ 13]`:
- no composite satisfies `(C_3)`;
- the composites that are not prime powers passing `(C_1)` are exactly `27173`, `2001341`,
  and `16024189487`, and none of them passes `(C_2)`;
- the composite prime powers passing `(C_2)` are exactly `16843 ^ 2` and `2124679 ^ 2`.

- **Barrier:** `external_compute_scale`: checking `9.32 × 10 ^ 12` odd composites (and
  `2 × 10 ^ 13` integers overall) exceeds Lean 4 kernel evaluation scale by many orders of
  magnitude.

## Formerly hypotheses, now proved in the kernel

The earlier version of this package took T2's two finite inputs as certificate hypotheses
(`T2FactorizationCertHyp`, `T2Step5CertHyp`). Both are now theorems (`T2Cert.lean`), and
`familyT2` and `cofactor_le_140` take no hypothesis:

- `noLargeSqFactor_le_140` and `step5_le_140` read the factorization of `w m - 1`,
  `2 ≤ m ≤ 140`, from `t2Table` (139 rows, up to 83 digits). Every factor is certified prime
  in the kernel: 647 Pocklington certificates (`pockCerts`, factors up to 72 digits,
  recursion depth 7, checked by `pocklington` and `certs_sound`) and trial division below
  `2 ^ 20`. These replace the upstream ECPP certificates, which the kernel cannot check.
- Step 5 decides each of the 384 candidates `(m, p)`, `p > 2 m`, in the kernel: parity for
  the 206 with even `m`, and Lucas's theorem modulo a prime `r ∣ m` for 176 of the 178 with
  odd `m`. The remaining two are `(9, 37)` (by Lemma C3 and `w 37 ≡ 7 (mod 9)`) and
  `(29, 937)`, which is `27173`.
