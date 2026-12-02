/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers

/-!
# Statement-fidelity calibration and non-vacuity tests

1. Calibration of the definitions: `w` against `C(2n, n) / 2`, `PassesC` on primes that pass
   (Wolstenholme) and composites that fail, both directions.
2. Non-vacuity: concrete inputs satisfying the hypotheses of the main theorems, including
   `n = 27173`, `p = 937` (cofactor `29`) for `cofactor_le_140`, a cofactor `m = 140` with a
   seven-digit prime for `familyT2`, and `(m, p) = (29, 937)` for `step5_le_140`.
3. `*_nonvacuous`: for every Challenge theorem with hypotheses, its canonical non-vacuity
   proposition `∃ binders, True`, witnessed. For `corollary2` the witness includes
   `WolstenholmePrimesBelowHyp [16843, 2124679] 17`, proved here in the kernel
   (`w p ≢ 1 (mod p ^ 4)` for every `5 ≤ p < 17`). Its negative test: the empty list fails at
   `B = 16844`, because `16843` is a Wolstenholme prime.
-/

public section

namespace WolstenholmeConversePrimePowers.Sanity

open WolstenholmeConversePrimePowers

/-! ### Calibration of `w` and `PassesC` -/

theorem w_zero_eq : w 0 = 1 := w_zero
theorem w_one_eq : w 1 = 1 := w_one
theorem w_five_eq : w 5 = 126 := w_five
theorem two_mul_w_five : 2 * w 5 = Nat.centralBinom 5 := two_mul_w (by norm_num)
theorem w_nine_eq : w 9 = 24310 := w_nine

/-- `5` passes `(C_3)`: `126 ≡ 1 (mod 125)` (Wolstenholme). -/
theorem passesC_five_three : PassesC 5 3 := by unfold PassesC; rw [w_five]; decide
/-- `7` passes `(C_3)`. -/
theorem passesC_seven_three : PassesC 7 3 := by unfold PassesC; rw [w_seven]; decide
/-- `3` passes `(C_2)` but not `(C_3)`: Wolstenholme needs `p ≥ 5`. -/
theorem passesC_three_two_not_three : PassesC 3 2 ∧ ¬ PassesC 3 3 := by
  unfold PassesC; rw [w_three]; decide
/-- `4` fails `(C_1)`. -/
theorem not_passesC_four_one : ¬ PassesC 4 1 := by unfold PassesC; rw [w_four]; decide
/-- `9` passes `(C_1)` but fails `(C_2)`. -/
theorem passesC_nine_one_not_two : PassesC 9 1 ∧ ¬ PassesC 9 2 := by
  unfold PassesC; rw [w_nine]; decide
/-- `25 = 5 ^ 2` passes `(C_1)` and fails `(C_2)` (5 is not a Wolstenholme prime). -/
theorem passesC_twentyfive_one : PassesC 25 1 :=
  passesC_pow_one (p := 5) (k := 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
theorem not_passesC_twentyfive_two : ¬ PassesC 25 2 := by
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num, passesC_sq_two_iff (by norm_num) le_rfl, w_five]
  decide
/-- `16843 ^ 2` passes `(C_2)`. -/
theorem passesC_16843_sq_two : PassesC (16843 ^ 2) 2 :=
  (passesC_sq_two_iff prime_16843 (by norm_num)).mpr w_16843_modEq_one_pow_four

/-- `NoLargeSqFactor` calibration: true at `m = 12`, while `3 ^ 2 ∣ w 3 - 1 = 9`, so the
`2 m < p` guard matters. -/
theorem noLargeSqFactor_twelve : NoLargeSqFactor 12 :=
  noLargeSqFactor_of_le_twelve (by norm_num) le_rfl
/-- `NoLargeSqFactor` can fail: at `m = 1`, `w 1 - 1 = 0`, so `3 ^ 2 ∣ w 1 - 1` with
`3 > 2 · 1`. -/
theorem not_noLargeSqFactor_one : ¬ NoLargeSqFactor 1 := fun h =>
  h 3 Nat.prime_three (by norm_num) (by rw [w_one]; norm_num)
theorem three_sq_dvd_w_three_sub_one : (3 : ℕ) ^ 2 ∣ w 3 - 1 := by rw [w_three]; decide

/-- `rad` calibration (affirmative): `rad 12 = 6` (`2 * 3`, dropping repeated prime factors). -/
theorem rad_twelve : rad 12 = 6 := by
  have hpf : (12 : ℕ).primeFactors = {2, 3} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hd, -⟩
      have := hp.two_le
      have : p ≤ 12 := Nat.le_of_dvd (by norm_num) hd
      interval_cases p <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hd (by decide) |
          exact absurd hp (by decide)
    · rintro (rfl | rfl) <;> exact ⟨by decide, by decide, by decide⟩
  unfold rad
  rw [hpf, Finset.prod_insert (by simp), Finset.prod_singleton]
  norm_num

/-- `rad` calibration (negative): `rad 12 ≠ 12`. -/
theorem rad_twelve_ne_twelve : rad 12 ≠ 12 := by
  rw [rad_twelve]
  decide

/-- `w_two_mul_mod_four` calibration at `m = 2` (even) and `m = 3` (odd). -/
theorem w_two_mul_mod_four_at_2_3 :
    w (2 * 2) % 4 = w 2 % 4 ∧ (w (2 * 3) + w 3) % 4 = 0 :=
  ⟨(w_two_mul_mod_four (m := 2) (by norm_num)).1 even_two,
    (w_two_mul_mod_four (m := 3) (by norm_num)).2 ⟨1, by norm_num⟩⟩

/-- `prefilter_exhaustiveness` at `n = 27173`: odd and passes `w 27173 ≡ 1 [MOD rad 27173]`. -/
theorem prefilter_exhaustiveness_at_27173 :
    Odd 27173 ∧ w 27173 ≡ 1 [MOD rad 27173] := by
  have h := prefilter_exhaustiveness (n := 27173) (by norm_num) not_prime_27173 passesC_27173
  exact ⟨h.1, h.2.1⟩

/-! ### Non-vacuity of the hypotheses of the main theorems -/

theorem lemmaA_at_25 : w 25 ≡ w 5 [MOD 5 ^ 6] := by
  simpa using lemmaA (p := 5) (a := 2) (n := 25) (by norm_num) le_rfl (by norm_num)
    (by norm_num)
theorem lemmaA_three_at_9 : w 9 ≡ w 3 [MOD 3 ^ 5] := by
  simpa using lemmaA_three (a := 2) (n := 9) (by norm_num) (by norm_num)

/-- Lemma A's modulus is not exceeded along a chain: `w 25 ≢ w 1 (mod 5 ^ 6)`. -/
theorem not_w_25_modEq_w_1 : ¬ w 25 ≡ w 1 [MOD 5 ^ 6] := by
  intro h
  have h' := (lemmaA (p := 5) (a := 2) (n := 25) (by norm_num) le_rfl (by norm_num)
    (by norm_num)).symm.trans h
  rw [show (25 : ℕ) / 5 = 5 by norm_num, w_five, w_one] at h'
  exact absurd h' (by decide)

/-- `cofactor_le_140` at `n = 27173`, `p = 937` (cofactor `29`): its hypotheses hold. -/
theorem cofactor_le_140_at_27173 :
    (PassesC 27173 1 ↔ 27173 = 27173) ∧ ¬ PassesC 27173 2 ∧ ¬ PassesC 27173 3 := by
  have h : Nat.factorization 27173 937 = 1 := by
    rw [show (27173 : ℕ) = 29 * 937 by norm_num, Nat.factorization_mul (by norm_num)
      (by norm_num), Finsupp.add_apply, Nat.Prime.factorization (by norm_num : Nat.Prime 29),
      Nat.Prime.factorization (by norm_num : Nat.Prime 937)]
    simp
  exact cofactor_le_140 (p := 937) (by norm_num) (by norm_num) (by rw [h]; norm_num)
    (by rw [h]; norm_num)

/-- `familyT2` at the largest cofactor `m = 140` and the prime `p = 1000003`. -/
theorem familyT2_at_140 : ¬ PassesC (140 * 1000003 ^ 2) 2 :=
  (familyT2 (m := 140) (p := 1000003) (k := 2) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num)).2.1

/-- `step5_le_140`'s hypotheses hold at `(m, p) = (29, 937)`: `937 ∣ w 29 - 1` and
`w (29 · 937) ≡ 1 (mod 29)`. -/
theorem step5_hyps_at_29 : 937 ∣ w 29 - 1 ∧ w (29 * 937) ≡ 1 [MOD 29] := by
  refine ⟨?_, ?_⟩
  · have h : 1 ≡ w 29 [MOD 937] := by
      unfold Nat.ModEq
      rw [w_29_mod_937]
    exact (Nat.modEq_iff_dvd' (w_pos 29)).mp h
  · have h := passesC_27173
    unfold PassesC at h
    rw [show (27173 : ℕ) ^ 1 = 29 * 937 by norm_num, show (27173 : ℕ) = 29 * 937 by norm_num]
      at h
    exact h.of_dvd (Dvd.intro 937 rfl)

/-- `familyT2pp`'s hypotheses hold (`m = 35`, `p = 13`: `13 ∤ 35`). -/
theorem familyT2pp_at_35 : ¬ PassesC (35 * 13 ^ 4) 1 :=
  familyT2pp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `familyT2ppp`'s hypotheses hold (`m = 5`). -/
theorem familyT2ppp_at_5 : ¬ PassesC (5 * 3 ^ 7) 1 :=
  familyT2ppp (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `familyT2_le_twelve`'s hypotheses hold (`m = 11`, `p = 53`, the `(C_1)` candidate). -/
theorem familyT2_le_twelve_at_11 : ¬ PassesC (11 * 53) 1 := by
  simpa using (familyT2_le_twelve (m := 11) (p := 53) (k := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl).1

/-! ### The hypothesis of `corollary2` at a small bound -/

/-- `WolstenholmePrimesBelowHyp [16843, 2124679] 17`, in the kernel: no `5 ≤ p < 17`, prime or
not, has `w p ≡ 1 (mod p ^ 4)`. -/
theorem wolstenholmePrimesBelowHyp_17 : WolstenholmePrimesBelowHyp [16843, 2124679] 17 := by
  refine ⟨fun p _ hp5 hp17 h => ?_⟩
  exfalso
  unfold Nat.ModEq at h
  interval_cases p <;>
    (rw [w_eq_div (by norm_num)] at h; exact absurd h (by decide +kernel))

/-- The hypothesis is not vacuous: with the empty list it fails at `B = 16844`, since `16843`
is a Wolstenholme prime (`w 16843 ≡ 1 (mod 16843 ^ 4)`). -/
theorem not_wolstenholmePrimesBelowHyp_nil_16844 : ¬ WolstenholmePrimesBelowHyp [] 16844 :=
  fun H => by
    simpa using H.mem_of_modEq 16843 prime_16843 (by norm_num) (by norm_num)
      w_16843_modEq_one_pow_four

/-- `corollary2` at `B = 17`: `13 ^ 2` fails `(C_3)` and `(C_2)`. -/
theorem corollary2_at_17 : ¬ PassesC (13 ^ 2) 3 ∧ ¬ PassesC (13 ^ 2) 2 := by
  obtain ⟨h3, h2⟩ := corollary2 wolstenholmePrimesBelowHyp_17 (p := 13) (k := 2)
    (by norm_num) (by norm_num) le_rfl
  exact ⟨h3, fun h => by obtain ⟨-, h | h⟩ := h2.mp h <;> omega⟩

/-! ### Canonical non-vacuity witnesses, one per Challenge theorem with hypotheses -/

theorem lemmaA_nonvacuous : ∃ (p : ℕ) (a : ℕ) (n : ℕ) (_ : Nat.Prime p) (_ : 5 ≤ p)
    (_ : 1 ≤ a) (_ : p ^ a ∣ n), True :=
  ⟨5, 1, 5, by norm_num, le_rfl, le_rfl, by norm_num, trivial⟩

theorem lemmaA_three_nonvacuous : ∃ (a : ℕ) (n : ℕ) (_ : 1 ≤ a) (_ : 3 ^ a ∣ n), True :=
  ⟨1, 3, le_rfl, by norm_num, trivial⟩

theorem wolstenholme_nonvacuous : ∃ (p : ℕ) (_ : Nat.Prime p) (_ : 5 ≤ p), True :=
  ⟨5, by norm_num, le_rfl, trivial⟩

theorem w_pow_modEq_six_nonvacuous : ∃ (p : ℕ) (_ : Nat.Prime p) (_ : 5 ≤ p) (k : ℕ)
    (_ : 1 ≤ k), True :=
  ⟨5, by norm_num, le_rfl, 1, le_rfl, trivial⟩

theorem passesC_sq_two_iff_nonvacuous : ∃ (p : ℕ) (_ : Nat.Prime p) (_ : 5 ≤ p), True :=
  ⟨7, by norm_num, by norm_num, trivial⟩

theorem passesC_sq_three_iff_nonvacuous : ∃ (p : ℕ) (_ : Nat.Prime p) (_ : 5 ≤ p), True :=
  ⟨11, by norm_num, by norm_num, trivial⟩

theorem not_passesC_pow_of_not_modEq_six_nonvacuous : ∃ (p : ℕ) (k : ℕ) (r : ℕ)
    (_ : Nat.Prime p) (_ : 5 ≤ p) (_ : 3 ≤ k) (_ : 2 ≤ r) (_ : ¬ w p ≡ 1 [MOD p ^ 6]),
    True :=
  ⟨5, 3, 2, by norm_num, le_rfl, le_rfl, le_rfl, by rw [w_five]; decide, trivial⟩

theorem passesC_pow_one_nonvacuous : ∃ (p : ℕ) (k : ℕ) (_ : Nat.Prime p) (_ : 5 ≤ p)
    (_ : 1 ≤ k) (_ : k ≤ 3), True :=
  ⟨5, 1, by norm_num, le_rfl, le_rfl, by norm_num, trivial⟩

theorem w_two_mul_mod_four_nonvacuous : ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨1, le_rfl, trivial⟩

theorem w_mod_four_ne_one_nonvacuous : ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem not_passesC_of_even_nonvacuous : ∃ (n : ℕ) (r : ℕ) (_ : 2 ∣ n) (_ : 2 ≤ n)
    (_ : 2 ≤ r), True :=
  ⟨2, 2, dvd_rfl, le_rfl, le_rfl, trivial⟩

theorem not_passesC_one_two_pow_mul_nonvacuous : ∃ (o : ℕ) (j : ℕ) (_ : Odd o) (_ : 3 ≤ o)
    (_ : 1 ≤ j), True :=
  ⟨3, 1, ⟨1, by norm_num⟩, le_rfl, le_rfl, trivial⟩

theorem w_three_pow_modEq_nonvacuous : ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem not_passesC_three_pow_nonvacuous : ∃ (k : ℕ) (r : ℕ) (_ : 2 ≤ k) (_ : 3 ≤ k * r),
    True :=
  ⟨2, 2, le_rfl, by norm_num, trivial⟩

theorem w_mul_three_pow_modEq_nine_nonvacuous : ∃ (_m : ℕ) (_k : ℕ), True :=
  ⟨1, 2, trivial⟩

theorem w_mul_three_pow_modEq_nonvacuous : ∃ (_m : ℕ) (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, 1, le_rfl, trivial⟩

theorem w_mul_pow_modEq_cube_nonvacuous : ∃ (p : ℕ) (_ : Nat.Prime p) (_ : 5 ≤ p) (_m : ℕ)
    (_k : ℕ), True :=
  ⟨5, by norm_num, le_rfl, 2, 2, trivial⟩

theorem lemmaB_nonvacuous : ∃ (p : ℕ) (_m : ℕ) (r : ℕ) (_ : Nat.Prime p) (_ : 5 ≤ p)
    (_ : r ≤ 3), True :=
  ⟨5, 2, 1, by norm_num, le_rfl, by norm_num, trivial⟩

/-- `17 ∣ w 4 - 1 = 34`, with `2 ≤ 4 < 17`. -/
theorem lemmaB_bounds_nonvacuous : ∃ (p : ℕ) (m : ℕ) (r : ℕ) (_ : Nat.Prime p) (_ : 5 ≤ p)
    (_ : 2 ≤ m) (_ : m < p) (_ : 1 ≤ r) (_ : p ^ r ∣ w m - 1), True :=
  ⟨17, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    by rw [w_four]; decide, trivial⟩

/-- `1 · 5 ^ 2 = 25` passes `(C_1)`. -/
theorem lemmaB_prime_nonvacuous : ∃ (p : ℕ) (m : ℕ) (k : ℕ) (_ : Nat.Prime p) (_ : 5 ≤ p)
    (_ : m < p) (_ : 2 ≤ k) (_ : PassesC (m * p ^ k) 1), True :=
  ⟨5, 1, 2, by norm_num, le_rfl, by norm_num, le_rfl,
    by rw [one_mul]; exact passesC_pow_one (by norm_num) le_rfl (by norm_num) (by norm_num),
    trivial⟩

/-- `1 · 5 ^ 1 = 5` passes `(C_3)`. -/
theorem pow_min_dvd_of_passesC_nonvacuous : ∃ (p : ℕ) (m : ℕ) (k : ℕ) (r : ℕ)
    (_ : Nat.Prime p) (_ : 5 ≤ p) (_ : PassesC (m * p ^ k) r), True :=
  ⟨5, 1, 1, 3, by norm_num, le_rfl, by rw [one_mul, pow_one]; exact passesC_five_three,
    trivial⟩

theorem familyT2_C23_of_noSq_nonvacuous : ∃ (m : ℕ) (_ : 2 ≤ m) (_ : NoLargeSqFactor m)
    (p : ℕ) (k : ℕ) (_ : Nat.Prime p) (_ : m < p) (_ : 1 ≤ k), True :=
  ⟨12, by norm_num, noLargeSqFactor_twelve, 13, 1, by norm_num, by norm_num, le_rfl, trivial⟩

theorem familyT2prime_C1_of_noSq_nonvacuous : ∃ (m : ℕ) (_ : 2 ≤ m)
    (_ : NoLargeSqFactor m) (p : ℕ) (k : ℕ) (_ : Nat.Prime p) (_ : m < p) (_ : 2 ≤ k),
    True :=
  ⟨12, by norm_num, noLargeSqFactor_twelve, 13, 2, by norm_num, by norm_num, le_rfl, trivial⟩

theorem noLargeSqFactor_of_le_twelve_nonvacuous : ∃ (m : ℕ) (_ : 2 ≤ m) (_ : m ≤ 12)
    (p : ℕ) (_ : Nat.Prime p) (_ : 2 * m < p), True :=
  ⟨12, by norm_num, le_rfl, 29, by norm_num, by norm_num, trivial⟩

theorem familyT2_le_twelve_nonvacuous : ∃ (m : ℕ) (p : ℕ) (k : ℕ) (_ : 2 ≤ m) (_ : m ≤ 12)
    (_ : Nat.Prime p) (_ : m < p) (_ : 1 ≤ k), True :=
  ⟨11, 53, 1, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, trivial⟩

theorem familyT2pp_nonvacuous : ∃ (m : ℕ) (p : ℕ) (k : ℕ) (_ : 2 ≤ m) (_ : m ≤ 140)
    (_ : Nat.Prime p) (_ : 5 ≤ p) (_ : p < m) (_ : ¬ p ∣ m) (_ : 1 ≤ k), True :=
  ⟨35, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    by norm_num, trivial⟩

theorem familyT2ppp_nonvacuous : ∃ (m : ℕ) (k : ℕ) (_ : 2 ≤ m) (_ : m ≤ 140) (_ : ¬ 3 ∣ m)
    (_ : 1 ≤ k), True :=
  ⟨5, 7, by norm_num, by norm_num, by decide, by norm_num, trivial⟩

theorem familyTwo_nonvacuous : ∃ (m : ℕ) (k : ℕ) (_ : 3 ≤ m) (_ : Odd m) (_ : 1 ≤ k), True :=
  ⟨3, 1, le_rfl, ⟨1, by norm_num⟩, le_rfl, trivial⟩

theorem noLargeSqFactor_le_140_nonvacuous : ∃ (m : ℕ) (_ : 2 ≤ m) (_ : m ≤ 140) (p : ℕ)
    (_ : Nat.Prime p) (_ : 2 * m < p), True :=
  ⟨140, by norm_num, le_rfl, 1000003, by norm_num, by norm_num, trivial⟩

theorem step5_le_140_nonvacuous : ∃ (m : ℕ) (p : ℕ) (_ : 2 ≤ m) (_ : m ≤ 140)
    (_ : Nat.Prime p) (_ : 2 * m < p) (_ : p ∣ w m - 1) (_ : w (m * p) ≡ 1 [MOD m]), True :=
  ⟨29, 937, by norm_num, by norm_num, by norm_num, by norm_num, step5_hyps_at_29.1,
    step5_hyps_at_29.2, trivial⟩

theorem familyT2_nonvacuous : ∃ (m : ℕ) (p : ℕ) (k : ℕ) (_ : 2 ≤ m) (_ : m ≤ 140)
    (_ : Nat.Prime p) (_ : m < p) (_ : 1 ≤ k), True :=
  ⟨140, 1000003, 2, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, trivial⟩

theorem cofactor_le_140_nonvacuous : ∃ (n : ℕ) (p : ℕ) (_ : Nat.Prime p) (_ : p ∣ n)
    (_ : 2 ≤ n / p ^ n.factorization p) (_ : n / p ^ n.factorization p ≤ 140), True := by
  have h : Nat.factorization 27173 937 = 1 := by
    rw [show (27173 : ℕ) = 29 * 937 by norm_num, Nat.factorization_mul (by norm_num)
      (by norm_num), Finsupp.add_apply, Nat.Prime.factorization (by norm_num : Nat.Prime 29),
      Nat.Prime.factorization (by norm_num : Nat.Prime 937)]
    simp
  exact ⟨27173, 937, by norm_num, by norm_num, by rw [h]; norm_num, by rw [h]; norm_num,
    trivial⟩

/-- `27173 = 29 · 937` is composite and passes `(C_1)`. -/
theorem prefilter_exhaustiveness_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (_ : ¬ Nat.Prime n) (_ : PassesC n 1), True :=
  ⟨27173, by norm_num, not_prime_27173, passesC_27173, trivial⟩

/-- `corollary2`'s hypotheses hold at `B = 17`, `p = 13`, `k = 2`. -/
theorem corollary2_nonvacuous : ∃ (B : ℕ) (_ : WolstenholmePrimesBelowHyp [16843, 2124679] B)
    (p : ℕ) (k : ℕ) (_ : Nat.Prime p) (_ : p < B) (_ : 2 ≤ k), True :=
  ⟨17, wolstenholmePrimesBelowHyp_17, 13, 2, by norm_num, by norm_num, le_rfl, trivial⟩

/-- `corollary2`'s non-cited hypotheses hold at `B = 17`, `p = 13`, `k = 2` (for cited-hypothesis
non-vacuity auditing when `WolstenholmePrimesBelowHyp` is listed in `external_hypotheses`). -/
theorem corollary2_cited_nonvacuous : ∃ (B : ℕ) (p : ℕ) (k : ℕ) (_ : Nat.Prime p)
    (_ : p < B) (_ : 2 ≤ k), True :=
  ⟨17, 13, 2, by norm_num, by norm_num, le_rfl, trivial⟩

end WolstenholmeConversePrimePowers.Sanity
