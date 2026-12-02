/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# Palomar Challenge: the converse of Wolstenholme's theorem — prime powers and the families
`n = m · p ^ k` with cofactor `2 ≤ m ≤ 140`

`w n = C(2n - 1, n - 1)`; condition `(C_r)` for `n` is `w n ≡ 1 (mod n ^ r)`.

1. **Lemma A** (Jacobsthal's congruence at `(2m, m)`, elementary proof): for a prime `p ≥ 5`,
   `a ≥ 1`, `p ^ a ∣ n`: `w n ≡ w (n / p) (mod p ^ (3a))`; at `p = 3` the modulus is
   `3 ^ (3a - 1)`; it fails at `p = 3` and `p = 2` with modulus `p ^ (3a)`.
2. **Wolstenholme's theorem** and **Corollary 1** (prime powers): `w (p ^ k) ≡ w p (mod p ^ 6)`;
   `p ^ 2` passes `(C_2)` iff `p` is a Wolstenholme prime and `(C_3)` iff
   `w p ≡ 1 (mod p ^ 6)`; if `w p ≢ 1 (mod p ^ 6)`, then `p ^ k`, `k ≥ 3`, fails `(C_2)` and
   `(C_3)`.
3. **`p = 2` and `p = 3`:** `w (2 m) ≡ (-1) ^ m w m (mod 4)` for `m ≥ 1` (`w_two_mul_mod_four`);
   `w n ≢ 1 (mod 4)` for `n ≥ 2`; `w (3 ^ k) ≡ 10 (mod 243)`.
4. **Lemma B, Lemma B′, Lemma C** and the family reduction
   `PassesC (m p ^ k) r → p ^ min (r k) 3 ∣ w m - 1`; the modulus `p ^ 3` of Lemma C cannot
   be raised to `p ^ (3 k)` (`m = 2`, `p = 5`, `k = 2`).
5. Kernel-checked families, witnesses, and search prefilter exhaustiveness: all `n = m p ^ k`
   with `2 ≤ m ≤ 12`, `p > m` prime (T2 for small `m`); all `2 ≤ m ≤ 140` with `5 ≤ p < m`,
   `p ∤ m` (T2″) or `p = 3`, `3 ∤ m` (T2‴); `27173 = 29 · 937` passes `(C_1)` and fails `(C_2)`;
   the residues of `w p` modulo `p ^ 4` and `p ^ 5` at the Wolstenholme primes `16843` and
   `2124679`; T2's two finite inputs for `2 ≤ m ≤ 140` (factorizations of `w m - 1` with
   Pocklington primality certificates, and step 5 by Lucas's theorem); hence **T2 and T2′**
   for `2 ≤ m ≤ 140`, every prime `p > m` and every `k ≥ 1`, the statement over every prime
   with cofactor in `[2, 140]`, and prefilter exhaustiveness (`prefilter_exhaustiveness`) for
   composite `(C_1)` solutions.
6. The one statement resting on an atomic external input, a `structure` hypothesis:
   Corollary 2 for `p < B`, given that every Wolstenholme prime below `B` lies in
   `[16843, 2124679]`. The finding's case `B = 10 ^ 11` takes that input from
   Booker–Hathi–Mossinghoff–Trudgian 2022.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

/-- `w n = C(2n - 1, n - 1)`. -/
def w (n : ℕ) : ℕ := Nat.choose (2 * n - 1) (n - 1)

/-- Condition `(C_r)`: `w n ≡ 1 (mod n ^ r)`. -/
def PassesC (n r : ℕ) : Prop := w n ≡ 1 [MOD n ^ r]

/-- No prime `p > 2 m` has `p ^ 2 ∣ w m - 1`. -/
def NoLargeSqFactor (m : ℕ) : Prop := ∀ p, p.Prime → 2 * m < p → ¬ p ^ 2 ∣ w m - 1

/-- The radical `rad n = ∏_{p ∣ n} p`, the product of the distinct prime factors of `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Atomic hypothesis, a search to the bound `B`: every Wolstenholme prime `5 ≤ p < B` lies in
the list `S`. The case `S = [16843, 2124679]`, `B = 10 ^ 11` is the literature input (Booker,
Hathi, Mossinghoff and Trudgian, Ramanujan J. 58 (2022), Theorem 1.1). -/
structure WolstenholmePrimesBelowHyp (S : List ℕ) (B : ℕ) : Prop where
  mem_of_modEq : ∀ p : ℕ, p.Prime → 5 ≤ p → p < B → w p ≡ 1 [MOD p ^ 4] → p ∈ S

/-! ### 1. Lemma A -/

/-- **Lemma A** (Jacobsthal's congruence at `(2m, m)`). -/
theorem lemmaA {p a n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 1 ≤ a) (hn : p ^ a ∣ n) :
    w n ≡ w (n / p) [MOD p ^ (3 * a)] := by
  sorry

/-- **Lemma A at `p = 3`**: modulus `3 ^ (3a - 1)`. -/
theorem lemmaA_three {a n : ℕ} (ha : 1 ≤ a) (hn : 3 ^ a ∣ n) :
    w n ≡ w (n / 3) [MOD 3 ^ (3 * a - 1)] := by
  sorry

/-- Lemma A fails at `p = 3` with modulus `3 ^ 6` (`n = 9`). -/
theorem not_w_nine_modEq_w_three : ¬ w 9 ≡ w 3 [MOD 3 ^ 6] := by
  sorry

/-- Lemma A fails at `p = 2` with modulus `2 ^ 6` (`n = 4`). -/
theorem not_w_four_modEq_w_two : ¬ w 4 ≡ w 2 [MOD 2 ^ 6] := by
  sorry

/-- `w 9 = 24310`. -/
theorem w_nine : w 9 = 24310 := by
  sorry

/-! ### 2. Wolstenholme's theorem and Corollary 1 -/

/-- **Wolstenholme's theorem** (1862). -/
theorem wolstenholme {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : w p ≡ 1 [MOD p ^ 3] := by
  sorry

/-- **Corollary 1**: `w (p ^ k) ≡ w p (mod p ^ 6)`. -/
theorem w_pow_modEq_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    w (p ^ k) ≡ w p [MOD p ^ 6] := by
  sorry

/-- Corollary 1(a): `p ^ 2` passes `(C_2)` iff `p` is a Wolstenholme prime. -/
theorem passesC_sq_two_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PassesC (p ^ 2) 2 ↔ w p ≡ 1 [MOD p ^ 4] := by
  sorry

/-- Corollary 1(a): `p ^ 2` passes `(C_3)` iff `w p ≡ 1 (mod p ^ 6)`. -/
theorem passesC_sq_three_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PassesC (p ^ 2) 3 ↔ w p ≡ 1 [MOD p ^ 6] := by
  sorry

/-- Corollary 1(b): if `w p ≢ 1 (mod p ^ 6)`, then `p ^ k` (`k ≥ 3`) fails `(C_r)` for every
`r ≥ 2`. -/
theorem not_passesC_pow_of_not_modEq_six {p k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 3 ≤ k) (hr : 2 ≤ r) (hw : ¬ w p ≡ 1 [MOD p ^ 6]) : ¬ PassesC (p ^ k) r := by
  sorry

/-- Prime powers `p ^ k`, `1 ≤ k ≤ 3`, `p ≥ 5`, pass `(C_1)`. -/
theorem passesC_pow_one {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    PassesC (p ^ k) 1 := by
  sorry

/-! ### 3. The primes `2` and `3` -/

/-- The `p = 2` doubling congruence modulo `4`: for `m ≥ 1`, `w (2 m) ≡ w m (mod 4)` when `m` is
even, and `w (2 m) + w m ≡ 0 (mod 4)` when `m` is odd. -/
theorem w_two_mul_mod_four {m : ℕ} (hm : 1 ≤ m) :
    (Even m → w (2 * m) % 4 = w m % 4) ∧ (Odd m → (w (2 * m) + w m) % 4 = 0) := by
  sorry

/-- `w n ≢ 1 (mod 4)` for every `n ≥ 2`. -/
theorem w_mod_four_ne_one {n : ℕ} (hn : 2 ≤ n) : w n % 4 ≠ 1 := by
  sorry

/-- No even `n ≥ 2` passes `(C_r)` for `r ≥ 2`. -/
theorem not_passesC_of_even {n r : ℕ} (hn2 : 2 ∣ n) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    ¬ PassesC n r := by
  sorry

/-- `n = 2 ^ j o` with `j ≥ 1` and odd `o ≥ 3` fails `(C_1)`. -/
theorem not_passesC_one_two_pow_mul {o j : ℕ} (ho : Odd o) (h3 : 3 ≤ o) (hj : 1 ≤ j) :
    ¬ PassesC (2 ^ j * o) 1 := by
  sorry

/-- `w (3 ^ k) ≡ 10 (mod 243)` for `k ≥ 1`. -/
theorem w_three_pow_modEq {k : ℕ} (hk : 1 ≤ k) : w (3 ^ k) ≡ 10 [MOD 243] := by
  sorry

/-- `3 ^ k` fails `(C_r)` whenever `k ≥ 2` and `k r ≥ 3`. -/
theorem not_passesC_three_pow {k r : ℕ} (hk : 2 ≤ k) (hkr : 3 ≤ k * r) :
    ¬ PassesC (3 ^ k) r := by
  sorry

/-- **Lemma C3**: `w (m 3 ^ k) ≡ w m (mod 9)`. -/
theorem w_mul_three_pow_modEq_nine (m k : ℕ) : w (m * 3 ^ k) ≡ w m [MOD 9] := by
  sorry

/-- **Lemma C3**: `w (m 3 ^ k) ≡ w (3 m) (mod 243)` for `k ≥ 1`. -/
theorem w_mul_three_pow_modEq (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    w (m * 3 ^ k) ≡ w (3 * m) [MOD 243] := by
  sorry

/-! ### 4. Lemma B, Lemma B′, Lemma C -/

/-- **Lemma C**: `w (m p ^ k) ≡ w m (mod p ^ 3)` for a prime `p ≥ 5`. -/
theorem w_mul_pow_modEq_cube {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m k : ℕ) :
    w (m * p ^ k) ≡ w m [MOD p ^ 3] := by
  sorry

/-- Lemma C's modulus `p ^ 3` cannot be raised to `p ^ (3 k)`: `w (2 · 5 ^ 2) ≢ w 2
(mod 5 ^ 6)`. -/
theorem not_w_mul_pow_modEq_cube_mul : ¬ w (2 * 5 ^ 2) ≡ w 2 [MOD 5 ^ (3 * 2)] := by
  sorry

/-- **Lemma B** (congruence). -/
theorem lemmaB {p m r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : r ≤ 3) :
    w (m * p) ≡ 1 [MOD p ^ r] ↔ p ^ r ∣ w m - 1 := by
  sorry

/-- **Lemma B** (bounds). -/
theorem lemmaB_bounds {p m r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2 ≤ m) (hmp : m < p)
    (hr : 1 ≤ r) (hd : p ^ r ∣ w m - 1) : 2 * m < p ∧ p ^ r ≤ w m - 1 := by
  sorry

/-- **Lemma B′**. -/
theorem lemmaB_prime {p m k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hmp : m < p) (hk : 2 ≤ k)
    (h : PassesC (m * p ^ k) 1) : p ^ 2 ∣ w m - 1 ∧ 2 * m < p := by
  sorry

/-- The family reduction (Lemma C, all `k`). -/
theorem pow_min_dvd_of_passesC {p m k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : PassesC (m * p ^ k) r) : p ^ min (r * k) 3 ∣ w m - 1 := by
  sorry

/-- Target T2 for one cofactor, `(C_2)` and `(C_3)`, from `NoLargeSqFactor m`. -/
theorem familyT2_C23_of_noSq {m : ℕ} (hm : 2 ≤ m) (hsq : NoLargeSqFactor m) {p k : ℕ}
    (hp : p.Prime) (hmp : m < p) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 2 ∧ ¬ PassesC (m * p ^ k) 3 := by
  sorry

/-- Corollary T2′ for one cofactor (`k ≥ 2`, `(C_1)`), from `NoLargeSqFactor m`. -/
theorem familyT2prime_C1_of_noSq {m : ℕ} (hm : 2 ≤ m) (hsq : NoLargeSqFactor m) {p k : ℕ}
    (hp : p.Prime) (hmp : m < p) (hk : 2 ≤ k) : ¬ PassesC (m * p ^ k) 1 := by
  sorry

/-! ### 5. Kernel-checked families and witnesses -/

/-- `NoLargeSqFactor m` for `2 ≤ m ≤ 12`. -/
theorem noLargeSqFactor_of_le_twelve {m : ℕ} (h2 : 2 ≤ m) (h12 : m ≤ 12) :
    NoLargeSqFactor m := by
  sorry

/-- T2 for `2 ≤ m ≤ 12`: no `n = m p ^ k` (`p > m` prime, `k ≥ 1`) passes `(C_1)`, `(C_2)`
or `(C_3)`. -/
theorem familyT2_le_twelve {m p k : ℕ} (h2 : 2 ≤ m) (h12 : m ≤ 12) (hp : p.Prime)
    (hmp : m < p) (hk : 1 ≤ k) :
    ¬ PassesC (m * p ^ k) 1 ∧ ¬ PassesC (m * p ^ k) 2 ∧ ¬ PassesC (m * p ^ k) 3 := by
  sorry

/-- Corollary T2″: `2 ≤ m ≤ 140`, prime `5 ≤ p < m`, `p ∤ m`, `k ≥ 1`. -/
theorem familyT2pp {m p k : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpm : p < m) (hpd : ¬ p ∣ m) (hk : 1 ≤ k) : ¬ PassesC (m * p ^ k) 1 := by
  sorry

/-- Corollary T2‴: `2 ≤ m ≤ 140`, `3 ∤ m`, `k ≥ 1`. -/
theorem familyT2ppp {m k : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) (h3 : ¬ 3 ∣ m) (hk : 1 ≤ k) :
    ¬ PassesC (m * 3 ^ k) 1 := by
  sorry

/-- `p = 2`: odd `m ≥ 3`, `k ≥ 1`. -/
theorem familyTwo {m k : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hk : 1 ≤ k) :
    ¬ PassesC (m * 2 ^ k) 1 := by
  sorry

/-- `27173 = 29 · 937` passes `(C_1)`. -/
theorem passesC_27173 : PassesC 27173 1 := by
  sorry

/-- `27173` fails `(C_2)`. -/
theorem not_passesC_27173_two : ¬ PassesC 27173 2 := by
  sorry

/-- `16843` is a Wolstenholme prime. -/
theorem w_16843_modEq_one_pow_four : w 16843 ≡ 1 [MOD 16843 ^ 4] := by
  sorry

/-- `w 16843 ≢ 1 (mod 16843 ^ 5)`. -/
theorem not_w_16843_modEq_one_pow_five : ¬ w 16843 ≡ 1 [MOD 16843 ^ 5] := by
  sorry

/-- `2124679` is a Wolstenholme prime. -/
theorem w_2124679_modEq_one_pow_four : w 2124679 ≡ 1 [MOD 2124679 ^ 4] := by
  sorry

/-- `w 2124679 ≢ 1 (mod 2124679 ^ 5)`. -/
theorem not_w_2124679_modEq_one_pow_five : ¬ w 2124679 ≡ 1 [MOD 2124679 ^ 5] := by
  sorry

/-- T2's first finite input: for `2 ≤ m ≤ 140` no prime `p > 2 m` has `p ^ 2 ∣ w m - 1`. -/
theorem noLargeSqFactor_le_140 {m : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) : NoLargeSqFactor m := by
  sorry

/-- T2's second finite input (step 5): for `2 ≤ m ≤ 140` and a prime `p > 2 m` dividing
`w m - 1`, `w (m p) ≡ 1 (mod m)` only for `(m, p) = (29, 937)`. -/
theorem step5_le_140 {m p : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) (hp : p.Prime) (hmp : 2 * m < p)
    (hd : p ∣ w m - 1) (hw : w (m * p) ≡ 1 [MOD m]) : m = 29 ∧ p = 937 := by
  sorry

/-- **T2 and T2′**: `2 ≤ m ≤ 140`, every prime `p > m`, every `k ≥ 1`. -/
theorem familyT2 {m p k : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) (hp : p.Prime) (hmp : m < p)
    (hk : 1 ≤ k) :
    (PassesC (m * p ^ k) 1 ↔ m * p ^ k = 27173) ∧ ¬ PassesC (m * p ^ k) 2 ∧
      ¬ PassesC (m * p ^ k) 3 := by
  sorry

/-- **The statement over every prime**: a prime `p ∣ n` with cofactor
`n / p ^ v_p(n) ∈ [2, 140]`. -/
theorem cofactor_le_140 {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (h2 : 2 ≤ n / p ^ n.factorization p) (h140 : n / p ^ n.factorization p ≤ 140) :
    (PassesC n 1 ↔ n = 27173) ∧ ¬ PassesC n 2 ∧ ¬ PassesC n 3 := by
  sorry

/-- **Prefilter exhaustiveness (Lemma 44)**: every composite solution `n ≥ 2` to `(C_1)`
is odd, satisfies `w n ≡ 1 [MOD rad n]`, satisfies the base-`p` Kummer/Lucas no-carry digit
condition for every prime `p ∣ n`, and appears in both search partitions (largest-prime Route 1
with Branch L `2 * m < p ∧ w m ≡ 1 [MOD p]` or Branch S `p ^ 2 ≤ n`; smallest-prime Route 2
with `q ^ 2 ≤ n`, `q`-rough cofactor `m'`, and `q ^ 3 ≤ n ∨ m'.Prime`). -/
theorem prefilter_exhaustiveness {n : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime) (hc1 : PassesC n 1) :
    Odd n ∧
    w n ≡ 1 [MOD rad n] ∧
    (∀ p, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p n, 2 * d < p) ∧
      ((Nat.digits p n).map fun d => Nat.choose (2 * d) d).prod ≡ 2 [MOD p]) ∧
    (∃ p m, p.Prime ∧ 3 ≤ p ∧ Odd m ∧ 3 ≤ m ∧ n = p * m ∧
      (∀ r, r.Prime → r ∣ m → r ≤ p) ∧
      ((2 * m < p ∧ w m ≡ 1 [MOD p]) ∨ p ^ 2 ≤ n)) ∧
    (∃ q m', q.Prime ∧ 3 ≤ q ∧ Odd m' ∧ 3 ≤ m' ∧ n = q * m' ∧ q ^ 2 ≤ n ∧
      (∀ r, r.Prime → r ∣ m' → q ≤ r) ∧
      (q ^ 3 ≤ n ∨ m'.Prime)) := by
  sorry

/-! ### 6. The statement resting on an atomic external input -/

/-- **Corollary 2**: composite prime powers with `p < B`; the finding's case is
`B = 10 ^ 11`. -/
theorem corollary2 {B : ℕ} (H : WolstenholmePrimesBelowHyp [16843, 2124679] B) {p k : ℕ}
    (hp : p.Prime) (hplt : p < B) (hk : 2 ≤ k) :
    ¬ PassesC (p ^ k) 3 ∧ (PassesC (p ^ k) 2 ↔ k = 2 ∧ (p = 16843 ∨ p = 2124679)) := by
  sorry

end WolstenholmeConversePrimePowers
