# Blind first reading: `WolstenholmeConversePrimePowers` (module `Challenge`)

## 1. Packet identity and counts

- Canonical JSON SHA-256 of `fidelity-packet.json` (sorted keys, compact separators, UTF-8): `b1162eb59b579b8dd7c3aa680d2a337a4f92953dd58920c9aea5f55051a790ee` (recomputed; matches the brief).
- Raw file SHA-256: `c32a257dfb5b6ed06156dcf907eb9d06834ec5a734d675b9e5cbd41283a4b3f9` (recomputed; matches).
- Counts: 5 definitions/structures, 44 theorems, 13 footgun entries.
- `backtranslation.json` SHA-256: `cfa07dcc9c84479638b1cb22f809495b37dab56fed35f26587364ed40cae1464`; it has 5 definition entries and 44 rendering entries whose name sets equal the packet's exactly (checked in Python before this file was written).

Reading conventions: all variables range over `Nat`. `a ≡ b [MOD m]` is `a % m = b % m`, so modulus 0 means equality and modulus 1 always holds. `-` is truncating subtraction, `/` floor division, `%` remainder. Below, `w(n) = C(2n-1, n-1)` and `C_r(n)` abbreviates `PassesC n r`.

## 2. Definitions and structures (5)

### `NoLargeSqFactor`

NoLargeSqFactor : N -> Prop. For a natural number m, NoLargeSqFactor m holds iff for every prime p with 2m < p, p^2 does not divide w m - 1 (Nat subtraction). Since w m >= 1 for all m (w 0 = C(0, 0) = 1, w 1 = C(1, 0) = 1), the subtraction never truncates and w m - 1 is the true integer w(m) - 1. Edge cases: for m = 0 and m = 1, w m - 1 = 0 and every p^2 divides 0, so NoLargeSqFactor 0 and NoLargeSqFactor 1 are FALSE (primes larger than 0 and 2 exist). For m >= 2 it says: no prime p > 2m divides w(m) - 1 to at least the second power.

### `PassesC`

PassesC : N -> N -> Prop. PassesC n r holds iff w n == 1 (mod n^r) (Nat.ModEq (n^r) (w n) 1, i.e. (w n) % (n^r) = 1 % (n^r)). Edge cases: r = 0 gives modulus n^0 = 1 (including 0^0 = 1), so PassesC n 0 is always true. n = 1 gives modulus 1, so PassesC 1 r is always true. n = 0 with r >= 1 gives modulus 0, where Nat.ModEq is equality; since w 0 = 1, PassesC 0 r is true for every r. So PassesC is trivially true for n in {0, 1} and for r = 0; it is a nontrivial condition only for n >= 2 and r >= 1.

### `WolstenholmePrimesBelowHyp`

WolstenholmePrimesBelowHyp : List N -> N -> Prop, a structure (Prop) with exactly one explicit field mem_of_modEq (constructor WolstenholmePrimesBelowHyp.mk, implicit S and B). WolstenholmePrimesBelowHyp S B holds iff for every natural p that is prime with 5 <= p and p < B and w p == 1 (mod p^4), p is an element of the list S. It is one-directional: it does not require that members of S be prime, be below B, or satisfy the congruence; it only says the list S contains every such prime below B. For B <= 5 the condition is vacuous and holds for every S. It is a hypothesis that must be supplied; the packet contains no theorem establishing it for any specific S and B.

### `rad`

rad : N -> N. rad n is the product of the distinct primes dividing n (product over n.primeFactors of p). Edge cases: Nat.primeFactors 0 = empty and Nat.primeFactors 1 = empty, so rad 0 = 1 and rad 1 = 1 (empty product). For n >= 2, rad n is the usual squarefree kernel and divides n.

### `w`

w : N -> N, w n = Nat.choose (2 * n - 1) (n - 1) with Nat truncating subtraction, i.e. w n = C(2n - 1, n - 1). For n >= 1 this is the central-type binomial coefficient C(2n - 1, n - 1) = C(2n, n) / 2. Edge cases: n = 0 gives 2*0 - 1 = 0 and 0 - 1 = 0, so w 0 = C(0, 0) = 1 (a junk value; the formula C(2n, n)/2 would give 1/2); n = 1 gives w 1 = C(1, 0) = 1; w 2 = 3, w 3 = 10, w 4 = 35, w 9 = 24310. Since n - 1 <= 2n - 1 always, w n >= 1 for every n.

## 3. Theorems (44), read from their kernel statements

1. **`cofactor_le_140`**: For all naturals n and p (implicit): if p is prime, p divides n, and the p-free cofactor m = n / p^(v_p(n)) (Nat floor division by p raised to n.factorization p, which here is exact because p^(v_p(n)) divides n) satisfies 2 <= m <= 140, then (PassesC n 1 iff n = 27173) and not PassesC n 2 and not PassesC n 3. In words: every n having some prime divisor p whose complementary cofactor lies in [2, 140] satisfies w n == 1 (mod n) only for n = 27173, and never satisfies w n == 1 (mod n^2) or (mod n^3). No size condition relates p and m; p may be 2 or 3 and p may be smaller than m. n = 0 is excluded automatically (factorization 0 = 0 gives cofactor 0 < 2); n = p^a is excluded (cofactor 1). w(n) denotes the Lean function w n = C(2n - 1, n - 1) on naturals with truncating subtraction (so w 0 = w 1 = 1 and w n >= 1 for every n); PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
2. **`corollary2`**: For every natural B: ASSUMING WolstenholmePrimesBelowHyp [16843, 2124679] B (an unproved conditional hypothesis: every prime p with 5 <= p < B and w p == 1 (mod p^4) is 16843 or 2124679), then for all naturals p and k with p prime, p < B, and k >= 2: not PassesC (p^k) 3, and (PassesC (p^k) 2 iff (k = 2 and (p = 16843 or p = 2124679))). The primes p = 2 and p = 3 are included (no 5 <= p restriction in the conclusion). The conclusion is only as strong as the B for which the hypothesis is actually established; the packet proves it for no B > 5 (for B <= 5 it is vacuous and the conclusion only concerns p in {2, 3}). If B <= 16843 the right-hand side of the iff is unsatisfiable under p < B, so the statement says PassesC (p^k) 2 fails for all such p. PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
3. **`familyT2`**: For all naturals m, p, k: if 2 <= m <= 140, p is prime, m < p, and k >= 1, then (PassesC (m * p^k) 1 iff m * p^k = 27173) and not PassesC (m * p^k) 2 and not PassesC (m * p^k) 3. Here p > m >= 2 so p is coprime to m and p >= 3. PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
4. **`familyT2_C23_of_noSq`**: For every natural m with 2 <= m and NoLargeSqFactor m (no prime p > 2m has p^2 dividing w m - 1), and for all naturals p, k with p prime, m < p, and k >= 1: not PassesC (m * p^k) 2 and not PassesC (m * p^k) 3. No upper bound on m; NoLargeSqFactor m is a hypothesis here (proved separately for 2 <= m <= 140 by noLargeSqFactor_le_140). PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
5. **`familyT2_le_twelve`**: For all naturals m, p, k: if 2 <= m <= 12, p is prime, m < p, and k >= 1, then none of PassesC (m * p^k) 1, PassesC (m * p^k) 2, PassesC (m * p^k) 3 holds. PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
6. **`familyT2pp`**: For all naturals m, p, k: if 2 <= m <= 140, p is prime, 5 <= p, p < m, p does not divide m, and k >= 1, then not PassesC (m * p^k) 1, i.e. w(m * p^k) is not congruent to 1 modulo m * p^k. Only exponent r = 1 is addressed. PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
7. **`familyT2ppp`**: For all naturals m, k: if 2 <= m <= 140, 3 does not divide m, and k >= 1, then not PassesC (m * 3^k) 1. Only exponent r = 1 is addressed; no ordering between m and 3 is required beyond m >= 2 and 3 not dividing m. PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
8. **`familyT2prime_C1_of_noSq`**: For every natural m with 2 <= m and NoLargeSqFactor m, and for all naturals p, k with p prime, m < p, and k >= 2 (note: k >= 2, not 1): not PassesC (m * p^k) 1. NoLargeSqFactor m is a hypothesis (no upper bound on m). PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
9. **`familyTwo`**: For all naturals m, k: if m >= 3, m is odd, and k >= 1, then not PassesC (m * 2^k) 1; i.e. no n = m * 2^k with odd m >= 3 and k >= 1 satisfies w n == 1 (mod n). (Powers of 2 alone, m = 1, are not covered.) PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
10. **`lemmaA`**: For all naturals p, a, n: if p is prime, 5 <= p, a >= 1, and p^a divides n, then w n == w (n / p) (mod p^(3a)), where n / p is Nat floor division, exact here because p divides n. n = 0 is allowed (then n / p = 0 and the statement is trivial). w(n) denotes the Lean function w n = C(2n - 1, n - 1) on naturals with truncating subtraction (so w 0 = w 1 = 1 and w n >= 1 for every n).
11. **`lemmaA_three`**: For all naturals a, n: if a >= 1 and 3^a divides n, then w n == w (n / 3) (mod 3^(3a - 1)). n / 3 is exact Nat division (3 divides n); 3a - 1 is Nat subtraction that does not truncate because a >= 1 gives 3a - 1 >= 2. n = 0 is allowed (trivial). w(n) denotes the Lean function w n = C(2n - 1, n - 1) on naturals with truncating subtraction (so w 0 = w 1 = 1 and w n >= 1 for every n).
12. **`lemmaB`**: For all naturals p, m, r: if p is prime, 5 <= p, and r <= 3, then w(m * p) == 1 (mod p^r) iff p^r divides w m - 1. The Nat subtraction w m - 1 never truncates (w m >= 1), so the right side is exactly w m == 1 (mod p^r). m is unrestricted (m = 0: both sides true since w 0 = 1; r = 0: both sides trivially true). w(n) denotes the Lean function w n = C(2n - 1, n - 1) on naturals with truncating subtraction (so w 0 = w 1 = 1 and w n >= 1 for every n).
13. **`lemmaB_bounds`**: For all naturals p, m, r: if p is prime, 5 <= p, 2 <= m, m < p, r >= 1, and p^r divides w m - 1, then 2m < p and p^r <= w m - 1. The subtraction is exact (w m >= 3 for m >= 2, so w m - 1 >= 2 > 0, making the size bound meaningful). w(n) denotes the Lean function w n = C(2n - 1, n - 1) on naturals with truncating subtraction (so w 0 = w 1 = 1 and w n >= 1 for every n).
14. **`lemmaB_prime`**: For all naturals p, m, k: if p is prime, 5 <= p, m < p, k >= 2, and PassesC (m * p^k) 1, then p^2 divides w m - 1 and 2m < p. m = 0 and m = 1 are permitted by the hypotheses; there w m - 1 = 0 so the divisibility is trivial and 2m < p holds since p >= 5 (no vacuity issue, just trivial instances). PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
15. **`noLargeSqFactor_le_140`**: For every natural m with 2 <= m <= 140, NoLargeSqFactor m holds: no prime p > 2m has p^2 dividing w m - 1. (m = 0 and m = 1, where NoLargeSqFactor is false, are excluded.)
16. **`noLargeSqFactor_of_le_twelve`**: For every natural m with 2 <= m <= 12, NoLargeSqFactor m holds. (This is a special case of noLargeSqFactor_le_140.)
17. **`not_passesC_27173_two`**: not PassesC 27173 2, i.e. w 27173 = C(54345, 27172) is not congruent to 1 modulo 27173^2.
18. **`not_passesC_of_even`**: For all naturals n, r: if 2 divides n, n >= 2, and r >= 2, then not PassesC n r, i.e. no even n >= 2 has w n == 1 (mod n^r) for r >= 2. PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
19. **`not_passesC_one_two_pow_mul`**: For all naturals o, j: if o is odd, o >= 3, and j >= 1, then not PassesC (2^j * o) 1. Up to commutativity of multiplication this is the same statement as familyTwo. PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
20. **`not_passesC_pow_of_not_modEq_six`**: For all naturals p, k, r: if p is prime, 5 <= p, k >= 3, r >= 2, and w p is NOT congruent to 1 modulo p^6, then not PassesC (p^k) r. The non-congruence modulo p^6 is a hypothesis on p. PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
21. **`not_passesC_three_pow`**: For all naturals k, r: if k >= 2 and k * r >= 3, then not PassesC (3^k) r, i.e. w(3^k) is not congruent to 1 modulo 3^(k r). (k = 1 is excluded; r = 1 is allowed when k >= 3; r = 0 is impossible since k * 0 = 0 < 3.) PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
22. **`not_w_16843_modEq_one_pow_five`**: w 16843 = C(33685, 16842) is NOT congruent to 1 modulo 16843^5.
23. **`not_w_2124679_modEq_one_pow_five`**: w 2124679 = C(4249357, 2124678) is NOT congruent to 1 modulo 2124679^5.
24. **`not_w_four_modEq_w_two`**: w 4 is NOT congruent to w 2 modulo 2^6 = 64 (w 4 = 35, w 2 = 3; difference 32). A concrete instance showing the lemmaA-type congruence (p = 2, a = 2, n = 4, modulus p^(3a)) fails for p = 2.
25. **`not_w_mul_pow_modEq_cube_mul`**: w(2 * 5^2) = w 50 is NOT congruent to w 2 = 3 modulo 5^(3*2) = 5^6 = 15625. A concrete instance showing w(m p^k) == w m cannot be strengthened from modulus p^3 to p^(3k) (p = 5, m = 2, k = 2).
26. **`not_w_nine_modEq_w_three`**: w 9 is NOT congruent to w 3 modulo 3^6 = 729 (w 9 = 24310, w 3 = 10, difference 24300 = 2^2 * 3^5 * 5^2). A concrete instance showing the exponent 3a - 1 in lemmaA_three cannot be raised to 3a for p = 3 (a = 2, n = 9).
27. **`passesC_27173`**: PassesC 27173 1: w 27173 = C(54345, 27172) is congruent to 1 modulo 27173 (27173 = 29 * 937 is composite).
28. **`passesC_pow_one`**: For all naturals p, k: if p is prime, 5 <= p, and 1 <= k <= 3, then PassesC (p^k) 1, i.e. w(p^k) == 1 (mod p^k). PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
29. **`passesC_sq_three_iff`**: For every prime p >= 5: PassesC (p^2) 3 (w(p^2) == 1 mod p^6) iff w p == 1 (mod p^6). PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
30. **`passesC_sq_two_iff`**: For every prime p >= 5: PassesC (p^2) 2 (w(p^2) == 1 mod p^4) iff w p == 1 (mod p^4). PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
31. **`pow_min_dvd_of_passesC`**: For all naturals p, m, k, r: if p is prime, 5 <= p, and PassesC (m * p^k) r, then p^(min(r k, 3)) divides w m - 1 (Nat subtraction, exact since w m >= 1). m, k, r are unrestricted: k = 0 or r = 0 gives p^0 = 1 (trivial); m = 0 gives w 0 - 1 = 0 (trivial); m = 1 gives w 1 - 1 = 0 (trivial). PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
32. **`prefilter_exhaustiveness`**: For every natural n with n >= 2, n not prime, and PassesC n 1 (w n == 1 mod n), all of the following hold: (a) n is odd; (b) w n == 1 (mod rad n) (immediate from (mod n) since rad n divides n); (c) for every prime p dividing n, every entry d of Nat.digits p n (the base-p digit list of n, least significant first, no leading zeros) satisfies 2d < p, and the product over that digit list of C(2d, d) is congruent to 2 modulo p; (d) there exist naturals p, m with p prime, p >= 3, m odd, m >= 3, n = p m, every prime r dividing m satisfies r <= p (so p is the largest prime factor of n), and either (2m < p and w m == 1 mod p) or p^2 <= n (equivalently m >= p); (e) there exist naturals q, m' with q prime, q >= 3, m' odd, m' >= 3, n = q m', q^2 <= n, every prime r dividing m' satisfies q <= r (so q is the smallest prime factor of n), and either q^3 <= n or m' is prime. Note (e) and (b) add nothing beyond n being an odd composite satisfying PassesC n 1; the substantive necessary conditions are (a), (c) and the disjunction in (d). PassesC n r means w n == 1 (mod n^r) as Nat.ModEq, where modulus 0 means equality and modulus 1 is always satisfied.
33. **`step5_le_140`**: For all naturals m, p: if 2 <= m <= 140, p is prime, 2m < p, p divides w m - 1 (exact Nat subtraction), and w(m p) == 1 (mod m), then m = 29 and p = 937. w(n) denotes the Lean function w n = C(2n - 1, n - 1) on naturals with truncating subtraction (so w 0 = w 1 = 1 and w n >= 1 for every n).
34. **`w_16843_modEq_one_pow_four`**: w 16843 = C(33685, 16842) is congruent to 1 modulo 16843^4.
35. **`w_2124679_modEq_one_pow_four`**: w 2124679 = C(4249357, 2124678) is congruent to 1 modulo 2124679^4.
36. **`w_mod_four_ne_one`**: For every natural n >= 2, (w n) % 4 (Nat remainder) is not 1. (n = 1 is correctly excluded: w 1 = 1.)
37. **`w_mul_pow_modEq_cube`**: For every prime p >= 5 and ALL naturals m, k (explicit, unrestricted): w(m p^k) == w m (mod p^3). m = 0 and k = 0 give trivial instances.
38. **`w_mul_three_pow_modEq`**: For every natural m and every natural k >= 1: w(m * 3^k) == w(3m) (mod 243 = 3^5). m = 0 gives a trivial instance.
39. **`w_mul_three_pow_modEq_nine`**: For ALL naturals m, k: w(m * 3^k) == w m (mod 9). k = 0 and m = 0 give trivial instances.
40. **`w_nine`**: w 9 = 24310, i.e. C(17, 8) = 24310.
41. **`w_pow_modEq_six`**: For every prime p >= 5 and every natural k >= 1: w(p^k) == w p (mod p^6).
42. **`w_three_pow_modEq`**: For every natural k >= 1: w(3^k) == 10 (mod 243). (k = 1: w 3 = 10.)
43. **`w_two_mul_mod_four`**: For every natural m >= 1: (if m is even then (w(2m)) % 4 = (w m) % 4) and (if m is odd then (w(2m) + w m) % 4 = 0), with % the Nat remainder. m = 0 is excluded.
44. **`wolstenholme`**: For every prime p >= 5: w p == 1 (mod p^3), i.e. C(2p - 1, p - 1) is congruent to 1 modulo p^3.

## 4. Footgun entries (13), assessed independently

| # | Declaration | Kind | Assessment |
|---|---|---|---|
| 1 | `NoLargeSqFactor` | `nat_truncating_sub` | `w m - 1`: never truncates because `w m ≥ 1` for every m. At m ∈ {0, 1} it equals 0, which makes `NoLargeSqFactor` false there; every user assumes or proves it only for m ≥ 2. Benign. |
| 2 | `cofactor_le_140` | `division_operator` | `n / p ^ n.factorization p` is exact because `p^(v_p n) ∣ n`; at n = 0 it is 0/1 = 0, excluded by `2 ≤ ...`. Benign. |
| 3 | `lemmaA` | `division_operator` | `n / p` is exact since `p ∣ p^a ∣ n` with a ≥ 1; n = 0 gives a trivial instance. Benign. |
| 4 | `lemmaA_three` | `division_operator` | `n / 3` is exact since `3 ∣ n` (a ≥ 1). Benign. |
| 5 | `lemmaA_three` | `nat_truncating_sub` | `3 * a - 1` with a ≥ 1 is ≥ 2; no truncation. Benign. |
| 6 | `lemmaB` | `nat_truncating_sub` | `w m - 1` is exact (w m ≥ 1); `p^r ∣ w m - 1` is exactly `w m ≡ 1 [MOD p^r]`. Benign. |
| 7 | `lemmaB_bounds` | `nat_truncating_sub` | `w m - 1` is exact and ≥ 2 for m ≥ 2, so `p^r ≤ w m - 1` is a real size bound, not a 0-artifact. Benign. |
| 8 | `lemmaB_prime` | `nat_truncating_sub` | `w m - 1` exact; for m ∈ {0, 1} it is 0 and the divisibility conclusion is trivially true (those instances are permitted but harmless). Benign. |
| 9 | `pow_min_dvd_of_passesC` | `nat_truncating_sub` | `w m - 1` exact; m ∈ {0, 1} give trivial instances. Benign. |
| 10 | `step5_le_140` | `nat_truncating_sub` | `w m - 1` exact and positive for m ≥ 2. Benign. |
| 11 | `w` | `nat_truncating_sub` | `2 * n - 1` and `n - 1` truncate only at n = 0, giving w 0 = C(0,0) = 1. This junk value makes `PassesC 0 r` true for all r (modulus 0^r = 0 for r ≥ 1 is equality, 1 = 1). Every theorem whose conclusion concerns `PassesC n r` with n possibly 0 either excludes it (n ≥ 2, cofactor ≥ 2, m ≥ 2 with p prime) or concludes a trivially true fact there. Not a soundness issue; noted for readers. |
| 12 | `w_mod_four_ne_one` | `modulo_operator` | `% 4` is the ordinary remainder on Nat; with n ≥ 2 the statement is the plain claim w n ≢ 1 (mod 4). Benign. |
| 13 | `w_two_mul_mod_four` | `modulo_operator` | `% 4` ordinary remainder; both parts are ordinary congruences mod 4. Benign. |

None of the 13 footguns changes the mathematical meaning of a statement for its intended (nontrivial) range. The only junk-value effect is `w 0 = 1`, which makes `PassesC 0 r`, `PassesC 1 r` and `PassesC n 0` trivially true; no theorem draws a nontrivial conclusion from those cases.

## 5. Flags

- **Conditional hypothesis (corollary2).** `WolstenholmePrimesBelowHyp [16843, 2124679] B` is assumed, not proved, and B is universally quantified. The packet contains no theorem concluding `WolstenholmePrimesBelowHyp` for any S, B. The statement is therefore conditional: its unconditional content is only for B where the hypothesis is separately established (vacuously for B ≤ 5). The hypothesis is one-directional (membership only).
- **Hypothesis-parameterized families.** `familyT2_C23_of_noSq` and `familyT2prime_C1_of_noSq` assume `NoLargeSqFactor m`; this is discharged only for 2 ≤ m ≤ 140 (`noLargeSqFactor_le_140`). `not_passesC_pow_of_not_modEq_six` assumes `¬ w p ≡ 1 [MOD p^6]`.
- **Exponent coverage.** `familyT2pp`, `familyT2ppp`, `familyTwo`, `not_passesC_one_two_pow_mul`, `familyT2prime_C1_of_noSq` conclude only about r = 1; `familyT2_C23_of_noSq` only about r ∈ {2, 3}; `familyT2prime_C1_of_noSq` requires k ≥ 2 (not k ≥ 1).
- **Trivial definitional edges.** `PassesC n r` is true for n ∈ {0, 1} and for r = 0; `NoLargeSqFactor` is false for m ∈ {0, 1}; `rad 0 = rad 1 = 1`; `w 0 = w 1 = 1`.
- **Redundancies (not errors).** `familyTwo` and `not_passesC_one_two_pow_mul` are the same statement up to the order of the product. `noLargeSqFactor_of_le_twelve` is implied by `noLargeSqFactor_le_140`. In `prefilter_exhaustiveness`, part (b) follows from `PassesC n 1` since `rad n ∣ n`, and part (e) follows from n being an odd composite (smallest prime factor q; m' = n/q is either prime or has all prime factors ≥ q, giving n ≥ q^3).
- **Scope of `cofactor_le_140`.** p may be 2 or 3 and may be smaller than the cofactor; the statement covers every n with at least one prime p whose p-free cofactor lies in [2, 140].
- **Negative-instance theorems** (`not_w_four_modEq_w_two`, `not_w_nine_modEq_w_three`, `not_w_mul_pow_modEq_cube_mul`, `not_w_*_modEq_one_pow_five`, `not_passesC_27173_two`) are closed numeric facts; read literally they show particular congruences fail (p = 2 and p = 3 analogues of `lemmaA` at full exponent; modulus p^3 not improvable to p^(3k) in `w_mul_pow_modEq_cube`; the two listed primes satisfy mod p^4 but not mod p^5).
- No vacuous hypothesis set was found: every theorem's hypotheses are satisfiable (instances exhibited by the spot-checks below, e.g. n = 27173 with p = 937 for `cofactor_le_140`, m = 29, p = 937 for `step5_le_140`).

## 6. Bounded Python spot-checks (foreground, finished before writing)

Scripts `spot_check.py` and `wprime_check.py` in this folder mirror the Lean definitions with Nat semantics (truncating subtraction, `x % 0 = x`, `0^0 = 1`, `rad 0 = 1`). They compute exact `w(n)` for n ≤ 30000 and test each statement on every instance in range. **0 failures.**

- Edge values: `PassesC 0 r` and `PassesC 1 r` true for r = 0..3; `w 0 - 1 = w 1 - 1 = 0`.
- Composite n ≤ 30000 with `PassesC n 1`: prime squares and cubes (squares of odd primes, cubes of primes ≥ 5; 27 is not a hit) plus 27173 = 29 · 937. `PassesC n 2` for n ≥ 2 holds only at odd primes in this range (3244 hits); `PassesC n 3` only at primes ≥ 5. `PassesC 27173 1` true, `PassesC 27173 2` false.
- Checked on all in-range instances: `w_mod_four_ne_one`, `not_passesC_of_even`, `w_two_mul_mod_four`, `wolstenholme`, `passesC_pow_one`, `w_pow_modEq_six`, `passesC_sq_two_iff`, `passesC_sq_three_iff`, `lemmaA`, `lemmaA_three`, `lemmaB` (r ≤ 3), `w_mul_pow_modEq_cube`, `pow_min_dvd_of_passesC` (r ≤ 3), `w_mul_three_pow_modEq_nine`, `w_mul_three_pow_modEq`, `w_three_pow_modEq`, `not_passesC_three_pow`, `familyTwo` / `not_passesC_one_two_pow_mul`, `cofactor_le_140` (n ≤ 30000, which also exercises `familyT2*`), all five parts of `prefilter_exhaustiveness` on every composite C1 hit.
- `w 9 = 24310`; `w 4 - w 2 = 32 ≢ 0 (mod 64)`; `w 9 - w 3 = 24300 ≡ 243 (mod 729)`; `w 50 - w 2 ≡ 14250 (mod 5^6)`: the four closed numeric statements agree.
- `w p mod p^e` via the product formula for p ∈ {16843, 2124679}: ≡ 1 for e = 3, 4 and not for e = 5, 6 (plus a direct `math.comb` cross-check for 16843). Agrees with the four Wolstenholme-prime closed statements.
- `noLargeSqFactor_of_le_twelve`: full factorization of `w m - 1`, 2 ≤ m ≤ 12; holds. `noLargeSqFactor_le_140`: only partially checked (no p^2 for primes 2m < p < 200000); full factorization of the up to 83-digit values was not attempted.
- `step5_le_140`: for every 2 ≤ m ≤ 140 and every prime 2m < p < 200000 with `p ∣ w m - 1`, `w(mp) mod m` was computed by prime-power Lucas-type factorial reduction and CRT (validated against `math.comb` for small inputs). The only hit is (m, p) = (29, 937). Primes p ≥ 200000 dividing `w m - 1` were not checked.
- `corollary2` hypothesis: the only prime 5 ≤ p < 30000 with `w p ≡ 1 [MOD p^4]` is 16843, so `WolstenholmePrimesBelowHyp [16843, 2124679] B` holds for B ≤ 30000 by this computation (a spot-check, not a proof in the packet).

## Verdict

All 5 definitions and 44 theorem statements were read literally from their kernel types; the 13 footguns are benign. The one material flag is that `corollary2` is conditional on the unproved, universally parameterized `WolstenholmePrimesBelowHyp [16843, 2124679] B`, and two family theorems are parameterized by `NoLargeSqFactor m`, which is discharged only for m ≤ 140. No statement was found vacuous, and no bounded spot-check contradicted any statement.
