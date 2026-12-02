# Canonical Claim Ledger (`wolstenholme-converse-prime-powers`)

Exact scope of all mathematical results proved in pure-kernel Lean 4 (`WolstenholmeConversePrimePowers`, 44 compared theorems in `Challenge.lean` / `comparator.json`: 43 unconditional and 1 conditional on the single atomic external search hypothesis `WolstenholmePrimesBelowHyp`) and the external compute-scale search execution outside the Lean kernel (`WolstenholmeConversePrimePowers/BARRIERS.md`).

## Notation

- Central half-binomial coefficient $w(n) := \binom{2n-1}{n-1}$ (`w n := Nat.choose (2 * n - 1) (n - 1)`), with $w(0) = w(1) = 1$ under natural-number subtraction and $2 w(n) = \binom{2n}{n}$ for $n \ge 1$.
- Wolstenholme congruence condition $(C_r)$ (`PassesC n r`): $w(n) \equiv 1 \pmod{n^r}$.
- Squarefree large-factor predicate `NoLargeSqFactor m`: no prime $p > 2m$ satisfies $p^2 \mid w(m) - 1$.
- Radical $\operatorname{rad}(n)$ (`rad n := ∏ p ∈ n.primeFactors, p`): the product of the distinct prime factors of $n$.
- Atomic external search hypothesis `WolstenholmePrimesBelowHyp S B`: every prime $p$ with $5 \le p < B$ and $w(p) \equiv 1 \pmod{p^4}$ belongs to the list $S$ (instantiated in the companion paper at $S = [16843, 2124679]$, $B = 10^{11}$ from Booker, Hathi, Mossinghoff, and Trudgian, *Ramanujan J.* 58 (2022), Theorem 1.1).

---

## Pure-Kernel Lean 4 Compared Claims (44 of 44 in `Challenge.lean`: 43 Unconditional, 1 Conditional)

### Group 1: Lemma A, the $p = 3$ Analogue, and Sharpness Witnesses (`Jacobsthal.lean`, `Witnesses.lean`; 5 theorems)

- **C01 (`lemmaA`):** For every prime $p \ge 5$, integer $a \ge 1$, and $n \in \mathbb{N}$ with $p^a \mid n$, Jacobsthal's congruence at $(2m, m)$ holds: $w(n) \equiv w(n / p) \pmod{p^{3a}}$.
- **C02 (`lemmaA_three`):** For every integer $a \ge 1$ and $n \in \mathbb{N}$ with $3^a \mid n$, the $p = 3$ analogue of Lemma A holds: $w(n) \equiv w(n / 3) \pmod{3^{3a - 1}}$.
- **C03 (`not_w_nine_modEq_w_three`):** Sharpness of Lemma A at $p = 3$: $w(9) \not\equiv w(3) \pmod{3^6}$.
- **C04 (`not_w_four_modEq_w_two`):** Sharpness of Lemma A at $p = 2$: $w(4) \not\equiv w(2) \pmod{2^6}$.
- **C05 (`w_nine`):** Exact hand-case evaluation $w(9) = 24310$.

### Group 2: Wolstenholme's Theorem and Corollary 1 for Prime Powers (`PrimePowers.lean`, `External.lean`; 6 theorems)

- **C06 (`wolstenholme`):** Wolstenholme's theorem (1862): for every prime $p \ge 5$, $w(p) \equiv 1 \pmod{p^3}$.
- **C07 (`w_pow_modEq_six`):** Corollary 1 stabilization modulo $p^6$: for every prime $p \ge 5$ and integer $k \ge 1$, $w(p^k) \equiv w(p) \pmod{p^6}$.
- **C08 (`passesC_sq_two_iff`):** Corollary 1(a) for $(C_2)$: for every prime $p \ge 5$, $p^2$ satisfies $(C_2)$ if and only if $w(p) \equiv 1 \pmod{p^4}$.
- **C09 (`passesC_sq_three_iff`):** Corollary 1(a) for $(C_3)$: for every prime $p \ge 5$, $p^2$ satisfies $(C_3)$ if and only if $w(p) \equiv 1 \pmod{p^6}$.
- **C10 (`not_passesC_pow_of_not_modEq_six`):** Corollary 1(b): for every prime $p \ge 5$, $k \ge 3$, and $r \ge 2$, if $w(p) \not\equiv 1 \pmod{p^6}$, then $p^k$ fails $(C_r)$.
- **C11 (`passesC_pow_one`):** For every prime $p \ge 5$ and $1 \le k \le 3$, the prime power $p^k$ satisfies $(C_1)$.

### Group 3: The Small Primes $p = 2$ and $p = 3$ (`PrimePowers.lean`; 8 theorems)

- **C12 (`w_two_mul_mod_four`):** Doubling congruence modulo $4$ (Lemma 14): for every integer $m \ge 1$, if $m$ is even then $w(2m) \bmod 4 = w(m) \bmod 4$, and if $m$ is odd then $(w(2m) + w(m)) \bmod 4 = 0$.
- **C13 (`w_mod_four_ne_one`):** Parity barrier modulo $4$: for every integer $n \ge 2$, $w(n) \bmod 4 \ne 1$.
- **C14 (`not_passesC_of_even`):** For every even integer $n \ge 2$ ($2 \mid n$) and every $r \ge 2$, $n$ fails $(C_r)$.
- **C15 (`not_passesC_one_two_pow_mul`):** For every odd integer $o \ge 3$ and $j \ge 1$, the even non-power-of-two $2^j o$ fails $(C_1)$.
- **C16 (`w_three_pow_modEq`):** Exact $3$-adic stabilization: for every integer $k \ge 1$, $w(3^k) \equiv 10 \pmod{243}$.
- **C17 (`not_passesC_three_pow`):** For all integers $k \ge 2$ and $r \in \mathbb{N}$ with $k r \ge 3$, $3^k$ fails $(C_r)$.
- **C18 (`w_mul_three_pow_modEq_nine`):** Lemma C3 modulo $9$: for all $m, k \in \mathbb{N}$, $w(m \cdot 3^k) \equiv w(m) \pmod{9}$.
- **C19 (`w_mul_three_pow_modEq`):** Lemma C3 modulo $243$: for all $m \in \mathbb{N}$ and $k \ge 1$, $w(m \cdot 3^k) \equiv w(3m) \pmod{243}$.

### Group 4: General Cofactor Congruences — Lemma C, Lemma B, Lemma B$'$, and Per-Cofactor Reductions (`PrimePowers.lean`, `T2Cert.lean`, `Families.lean`; 8 theorems)

- **C20 (`w_mul_pow_modEq_cube`):** Lemma C: for every prime $p \ge 5$ and all $m, k \in \mathbb{N}$, $w(m \cdot p^k) \equiv w(m) \pmod{p^3}$.
- **C21 (`not_w_mul_pow_modEq_cube_mul`):** Sharpness of Lemma C's modulus: $w(2 \cdot 5^2) \not\equiv w(2) \pmod{5^{3 \cdot 2}}$.
- **C22 (`lemmaB`):** Lemma B (congruence): for every prime $p \ge 5$, $m \in \mathbb{N}$, and $r \le 3$, $w(mp) \equiv 1 \pmod{p^r}$ if and only if $p^r \mid w(m) - 1$.
- **C23 (`lemmaB_bounds`):** Lemma B (bounds): for every prime $p \ge 5$, $2 \le m < p$, and $r \ge 1$, if $p^r \mid w(m) - 1$ then $2m < p$ and $p^r \le w(m) - 1$.
- **C24 (`lemmaB_prime`):** Lemma B$'$: for every prime $p \ge 5$, $m \in \mathbb{N}$ with $m < p$, and $k \ge 2$, if $m p^k$ satisfies $(C_1)$ then $p^2 \mid w(m) - 1$ and $2m < p$.
- **C25 (`pow_min_dvd_of_passesC`):** Family divisibility reduction: for every prime $p \ge 5$ and all $m, k, r \in \mathbb{N}$, if $m p^k$ satisfies $(C_r)$ then $p^{\min(rk, 3)} \mid w(m) - 1$.
- **C26 (`familyT2_C23_of_noSq`):** Per-cofactor $(C_2)$ and $(C_3)$ elimination: if $m \ge 2$ satisfies `NoLargeSqFactor m`, then for every prime $p > m$ and $k \ge 1$, $m p^k$ fails both $(C_2)$ and $(C_3)$.
- **C27 (`familyT2prime_C1_of_noSq`):** Per-cofactor T2$'$ $(C_1)$ elimination: if $m \ge 2$ satisfies `NoLargeSqFactor m`, then for every prime $p > m$ and $k \ge 2$, $m p^k$ fails $(C_1)$.

### Group 5: Kernel-Certified Families, Witnesses, Cofactor Classification $2 \le m \le 140$, and Prefilter Exhaustiveness (`Witnesses.lean`, `SmallPrimeFamilies.lean`, `PrimeCert.lean`, `PrimeCertLarge.lean`, `T2Cert.lean`, `External.lean`, `Prefilter.lean`; 16 theorems)

- **C28 (`noLargeSqFactor_of_le_twelve`):** Warm-up cofactor range: every $m$ with $2 \le m \le 12$ satisfies `NoLargeSqFactor m`.
- **C29 (`familyT2_le_twelve`):** Family elimination for $2 \le m \le 12$: for every $2 \le m \le 12$, prime $p > m$, and $k \ge 1$, $m p^k$ fails $(C_1)$, $(C_2)$, and $(C_3)$.
- **C30 (`familyT2pp`):** Corollary T2$''$: for every $2 \le m \le 140$, prime $5 \le p < m$ with $p \nmid m$, and $k \ge 1$, $m p^k$ fails $(C_1)$.
- **C31 (`familyT2ppp`):** Corollary T2$'''$: for every $2 \le m \le 140$ with $3 \nmid m$ and $k \ge 1$, $m \cdot 3^k$ fails $(C_1)$.
- **C32 (`familyTwo`):** Power-of-$2$ cofactor family: for every odd $m \ge 3$ and $k \ge 1$, $m \cdot 2^k$ fails $(C_1)$.
- **C33 (`passesC_27173`):** Positive composite witness: $27173$ ($= 29 \cdot 937$) satisfies $(C_1)$.
- **C34 (`not_passesC_27173_two`):** Composite refutation at $(C_2)$: $27173$ fails $(C_2)$.
- **C35 (`w_16843_modEq_one_pow_four`):** Wolstenholme prime certificate at $16843$: $w(16843) \equiv 1 \pmod{16843^4}$.
- **C36 (`not_w_16843_modEq_one_pow_five`):** Fifth-power non-congruence at $16843$: $w(16843) \not\equiv 1 \pmod{16843^5}$.
- **C37 (`w_2124679_modEq_one_pow_four`):** Wolstenholme prime certificate at $2124679$: $w(2124679) \equiv 1 \pmod{2124679^4}$.
- **C38 (`not_w_2124679_modEq_one_pow_five`):** Fifth-power non-congruence at $2124679$: $w(2124679) \not\equiv 1 \pmod{2124679^5}$.
- **C39 (`noLargeSqFactor_le_140`):** T2 first finite input: for every $2 \le m \le 140$, `NoLargeSqFactor m` holds (certified inside Lean via 647 Pocklington primality certificates and trial division below $2^{20}$).
- **C40 (`step5_le_140`):** T2 second finite input (step 5): for $2 \le m \le 140$ and prime $p > 2m$ with $p \mid w(m) - 1$ and $w(mp) \equiv 1 \pmod{m}$, necessarily $m = 29$ and $p = 937$.
- **C41 (`familyT2`):** Combined T2 and T2$'$ classification: for every $2 \le m \le 140$, prime $p > m$, and $k \ge 1$, $m p^k$ satisfies $(C_1)$ if and only if $m p^k = 27173$, and fails both $(C_2)$ and $(C_3)$.
- **C42 (`cofactor_le_140`):** Unified all-prime cofactor classification for $2 \le m \le 140$: for every $n \in \mathbb{N}$ with a prime factor $p \mid n$ whose $p$-free cofactor $m = n / p^{v_p(n)}$ satisfies $2 \le m \le 140$, $n$ satisfies $(C_1)$ if and only if $n = 27173$, and fails both $(C_2)$ and $(C_3)$.
- **C43 (`prefilter_exhaustiveness`):** Prefilter exhaustiveness (Lemma 44): every composite integer $n \ge 2$ satisfying $(C_1)$ is odd, satisfies $w(n) \equiv 1 \pmod{\operatorname{rad}(n)}$, satisfies for every prime $p \mid n$ the base-$p$ Kummer/Lucas no-carry digit condition ($\forall d \in \operatorname{digits}_p(n),\ 2d < p$ and $\prod_{d \in \operatorname{digits}_p(n)} \binom{2d}{d} \equiv 2 \pmod{p}$), lies in the largest-prime partition ($n = pm$ with prime $p \ge 3$, odd $p$-smooth $m \ge 3$, and either Branch L: $2m < p$ and $w(m) \equiv 1 \pmod{p}$, or Branch S: $p^2 \le n$), and lies in the smallest-prime partition ($n = q m'$ with prime $q \ge 3$, $q^2 \le n$, odd $q$-rough $m' \ge 3$, and either $q^3 \le n$ or $m'$ prime).

### Group 6: Conditional Prime-Power Classification Resting on One Atomic External Input (`External.lean`; 1 theorem)

- **C44 (`corollary2`):** Corollary 2 (conditional on `WolstenholmePrimesBelowHyp [16843, 2124679] B`): given `WolstenholmePrimesBelowHyp [16843, 2124679] B`, for every prime $p < B$ and exponent $k \ge 2$, the composite prime power $p^k$ fails $(C_3)$, and passes $(C_2)$ if and only if $k = 2$ and $p \in \{16843, 2124679\}$ (instantiated at $B = 10^{11}$ via Booker, Hathi, Mossinghoff, and Trudgian, 2022, Theorem 1.1).

---

## External Compute-Scale Result Outside the Lean Kernel (1 Barrier, Documented in `BARRIERS.md`)

- **E1 (Proposition 45 — bounded empirical search execution on $(1, 2 \times 10^{13}]$, `external_compute_scale`):** Dual-route C/Python exhaustive search (`t3a` independently re-closed row-for-row by `t3b`) covering all $9{,}324{,}104{,}090{,}729$ odd composites and powers $2^k$ ($2 \le k \le 44$) in $(1, 2 \times 10^{13}]$, matching identically on all $317{,}622$ prefilter survivors and confirming that on $(1, 2 \times 10^{13}]$, $(C_1)$ holds for exactly $317{,}086$ prime powers plus the three non-prime-powers $\{27173, 2001341, 16024189487\}$, $(C_2)$ holds for exactly $\{16843^2, 2124679^2\}$, and $(C_3)$ has zero composite solutions.
