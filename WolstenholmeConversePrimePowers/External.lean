/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import WolstenholmeConversePrimePowers.SmallPrimeFamilies
public import WolstenholmeConversePrimePowers.PrimeCertLarge
public import WolstenholmeConversePrimePowers.T2Cert
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Corollary 2, target T2 and the statement over every prime

One hypothesis, a single irreducible external input; it contains no step of Lemma A,
Lemma B, the chains, the CRT splits, the parity and `p = 3` arguments, or the kernel tables,
all of which are proved in this library.

* `WolstenholmePrimesBelowHyp S B`: every Wolstenholme prime `5 ≤ p < B` lies in the list
  `S`. The literature input is the case `S = [16843, 2124679]`, `B = 10 ^ 11`: Booker,
  Hathi, Mossinghoff and Trudgian, *Ramanujan J.* 58 (2022), Theorem 1.1. Small cases are
  kernel theorems (`Sanity.wolstenholmePrimesBelowHyp_17`).

Main results:

* `corollary2` (from that hypothesis at a bound `B`): every composite prime power `p ^ k`
  with `p < B` fails `(C_3)`, and passes `(C_2)` iff `k = 2` and `p ∈ {16843, 2124679}`. At
  `B = 10 ^ 11` this is Corollary 2 of the finding.
* `familyT2` (T2 and T2′, no hypothesis): for `2 ≤ m ≤ 140`, every prime `p > m` and every
  `k ≥ 1`, `m p ^ k` passes `(C_1)` iff `m p ^ k = 27173`, and fails `(C_2)` and `(C_3)`.
  Its two finite inputs are `noLargeSqFactor_le_140` and `step5_le_140` (`T2Cert`).
* `cofactor_le_140` (the statement over every prime, no hypothesis): if a prime `p ∣ n` has
  cofactor `n / p ^ v_p(n) ∈ [2, 140]`, then `n` passes `(C_1)` iff `n = 27173`, and fails
  `(C_2)` and `(C_3)`.
-/

@[expose] public section

namespace WolstenholmeConversePrimePowers

/-- **Atomic hypothesis: a search to the bound `B`**: every Wolstenholme prime `5 ≤ p < B`
lies in the list `S`. The case `S = [16843, 2124679]`, `B = 10 ^ 11` is the literature input
(Booker–Hathi–Mossinghoff–Trudgian 2022, Thm 1.1). -/
structure WolstenholmePrimesBelowHyp (S : List ℕ) (B : ℕ) : Prop where
  mem_of_modEq : ∀ p : ℕ, p.Prime → 5 ≤ p → p < B → w p ≡ 1 [MOD p ^ 4] → p ∈ S

/-- Corollary 1(b), contrapositive form of `passesC_pow_imp`: if `w p ≢ 1 (mod p ^ 6)`, then
`p ^ k` (`k ≥ 3`) fails `(C_r)` for every `r ≥ 2`. Unlike `passesC_pow_imp`, whose
hypothesis no known prime power satisfies, this form applies to every known prime. -/
theorem not_passesC_pow_of_not_modEq_six {p k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 3 ≤ k) (hr : 2 ≤ r) (hw : ¬ w p ≡ 1 [MOD p ^ 6]) : ¬ PassesC (p ^ k) r :=
  fun h => hw (passesC_pow_imp hp hp5 hk hr h)

theorem passesC_mono {n r s : ℕ} (hrs : r ≤ s) (h : PassesC n s) : PassesC n r := by
  unfold PassesC at *
  exact h.of_dvd (pow_dvd_pow n hrs)

/-! ### Corollary 2 -/

theorem not_modEq_six_of_special {p : ℕ} (hsp : p = 16843 ∨ p = 2124679) :
    ¬ w p ≡ 1 [MOD p ^ 6] := by
  intro h
  have h5 : w p ≡ 1 [MOD p ^ 5] := h.of_dvd (pow_dvd_pow p (by norm_num))
  rcases hsp with rfl | rfl
  · exact not_w_16843_modEq_one_pow_five h5
  · exact not_w_2124679_modEq_one_pow_five h5

/-- **Corollary 2** (composite prime powers with `p < B`; the finding's case is
`B = 10 ^ 11`): `p ^ k` (`k ≥ 2`) fails `(C_3)`, and passes `(C_2)` iff `k = 2` and
`p ∈ {16843, 2124679}`. -/
theorem corollary2 {B : ℕ} (H : WolstenholmePrimesBelowHyp [16843, 2124679] B) {p k : ℕ}
    (hp : p.Prime) (hplt : p < B) (hk : 2 ≤ k) :
    ¬ PassesC (p ^ k) 3 ∧ (PassesC (p ^ k) 2 ↔ k = 2 ∧ (p = 16843 ∨ p = 2124679)) := by
  have hS : ∀ q : ℕ, q.Prime → 5 ≤ q → q < B → w q ≡ 1 [MOD q ^ 4] →
      q = 16843 ∨ q = 2124679 := fun q hq hq5 hqB h4 => by
    simpa using H.mem_of_modEq q hq hq5 hqB h4
  have h2le : 2 ≤ p ^ k := by
    have := hp.two_le
    calc 2 ≤ p := this
      _ ≤ p ^ k := Nat.le_self_pow (by omega) p
  by_cases hp2 : p = 2
  · subst hp2
    have hd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    refine ⟨not_passesC_of_even hd h2le (by norm_num), ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact absurd h (not_passesC_of_even hd h2le le_rfl)
    · obtain ⟨_, h | h⟩ := h <;> omega
  by_cases hp3 : p = 3
  · subst hp3
    refine ⟨not_passesC_three_pow hk (by omega), ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact absurd h (not_passesC_three_pow hk (by omega))
    · obtain ⟨_, h | h⟩ := h <;> omega
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    rcases Nat.lt_or_ge p 5 with h | h
    · interval_cases p <;> first | omega | exact absurd hp (by norm_num)
    · exact h
  have h6imp : w p ≡ 1 [MOD p ^ 6] → False := fun h6 =>
    not_modEq_six_of_special (hS p hp hp5 hplt (h6.of_dvd (pow_dvd_pow p
      (by norm_num)))) h6
  refine ⟨fun h3 => ?_, ⟨fun h2 => ?_, fun hh => ?_⟩⟩
  · rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · have hk2 : k = 2 := by omega
      subst hk2
      exact h6imp ((passesC_sq_three_iff hp hp5).mp h3)
    · exact h6imp (passesC_pow_imp hp hp5 hk3 (by norm_num) h3)
  · have hsp := hS p hp hp5 hplt (passesC_pow_two_imp_wolstenholme hp hp5 hk h2)
    refine ⟨?_, hsp⟩
    by_contra hk2
    exact h6imp (passesC_pow_imp hp hp5 (by omega) le_rfl h2)
  · obtain ⟨hk2, hsp⟩ := hh
    subst hk2
    apply (passesC_sq_two_iff hp hp5).mpr
    rcases hsp with rfl | rfl
    · exact w_16843_modEq_one_pow_four
    · exact w_2124679_modEq_one_pow_four

/-! ### Target T2 -/

/-- **T2 and T2′**: for `2 ≤ m ≤ 140`, every prime `p > m` and every `k ≥ 1`, `m p ^ k`
passes `(C_1)` iff `m p ^ k = 27173 = 29 · 937`, and fails `(C_2)` and `(C_3)`. -/
theorem familyT2 {m p k : ℕ} (h2 : 2 ≤ m) (h140 : m ≤ 140) (hp : p.Prime) (hmp : m < p)
    (hk : 1 ≤ k) :
    (PassesC (m * p ^ k) 1 ↔ m * p ^ k = 27173) ∧ ¬ PassesC (m * p ^ k) 2 ∧
      ¬ PassesC (m * p ^ k) 3 := by
  have hsq := noLargeSqFactor_le_140 h2 h140
  refine ⟨⟨fun h => ?_, fun h => by rw [h]; exact passesC_27173⟩,
    familyT2_C23_of_noSq h2 hsq hp hmp hk⟩
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    by_cases hp5 : 5 ≤ p
    · rw [pow_one] at h ⊢
      obtain ⟨hd, hmod⟩ := (passesC_one_mul_prime_iff (by omega) hp hp5 hmp).mp h
      have hlt := two_mul_lt_of_dvd_w_sub_one hp (by omega) hmp hd
      obtain ⟨rfl, rfl⟩ := step5_le_140 h2 h140 hp hlt hd hmod
      norm_num
    · have hp3 : p = 3 := by
        have := hp.two_le
        have hp5' : p < 5 := by omega
        interval_cases p <;> first | rfl | omega | exact absurd hp (by norm_num)
      subst hp3
      have hm2 : m = 2 := by omega
      subst hm2
      exact absurd h (not_passesC_one_of_even_mul (by norm_num) even_two Nat.prime_three
        (by norm_num) le_rfl)
  · exact absurd h (familyT2prime_C1_of_noSq h2 hsq hp hmp hk2)

/-! ### The statement over every prime -/

/-- **Every `n` with a prime factor `p` whose cofactor `n / p ^ v_p(n)` lies in `[2, 140]`:**
`n` passes `(C_1)` iff `n = 27173`, and `n` fails `(C_2)` and `(C_3)`. (T2 and T2′ for
`p > m`, T2″ for `5 ≤ p < m`, T2‴ for `p = 3` and the parity argument for `p = 2`.) -/
theorem cofactor_le_140 {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (h2 : 2 ≤ n / p ^ n.factorization p) (h140 : n / p ^ n.factorization p ≤ 140) :
    (PassesC n 1 ↔ n = 27173) ∧ ¬ PassesC n 2 ∧ ¬ PassesC n 3 := by
  set k := n.factorization p with hk
  set m := n / p ^ k with hm
  have hn0 : n ≠ 0 := by
    intro h0
    rw [hm, h0, Nat.zero_div] at h2
    omega
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact hp.factorization_pos_of_dvd hn0 hpn
  have hnm : n = m * p ^ k := by
    rw [hm, hk, mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hpm : ¬ p ∣ m := by
    rw [hm, hk]
    exact Nat.not_dvd_ordCompl hp hn0
  have key : PassesC n 1 → n = 27173 := by
    intro h
    rw [hnm] at h ⊢
    by_cases hp2 : p = 2
    · subst hp2
      have hodd : Odd m := Nat.odd_iff.mpr (by omega)
      have hm3 : 3 ≤ m := by
        rcases hodd with ⟨c, hc⟩
        omega
      exact absurd h (familyTwo hm3 hodd hk1)
    by_cases hp3 : p = 3
    · subst hp3
      exact absurd h (familyT2ppp h2 h140 hpm hk1)
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 5 with h' | h'
      · interval_cases p <;> first | omega | exact absurd hp (by norm_num)
      · exact h'
    rcases Nat.lt_or_ge p m with hlt | hge
    · exact absurd h (familyT2pp h2 h140 hp hp5 hlt hpm hk1)
    · have hmp : m < p := by
        rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · exact absurd (dvd_of_eq heq.symm) hpm
        · exact hgt
      exact ((familyT2 h2 h140 hp hmp hk1).1).mp h
  refine ⟨⟨key, fun h => by rw [h]; exact passesC_27173⟩, fun h => ?_, fun h => ?_⟩
  · have := key (passesC_one_of_passesC (by norm_num) h)
    subst this
    exact not_passesC_27173_two h
  · have := key (passesC_one_of_passesC (by norm_num) h)
    subst this
    exact not_passesC_27173_two (passesC_mono (by norm_num) h)

end WolstenholmeConversePrimePowers
