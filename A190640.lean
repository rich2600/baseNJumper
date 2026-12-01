/-
Copyright 2026 Rich Wagner (GitHub: rich2600).
Licensed under the Apache License, Version 2.0; see the LICENSE file.
-/
import BaseNJumper

/-!
# OEIS A190640: the conjecture `a(n) = A055246(n) + 1`

A190640 is the increasing list of numbers whose base 3 expansion ends in 2 and contains no 1.
The OEIS entry carries the conjecture (Michel Marcus, 2016) that `a(n) = A055246(n) + 1`.

A055246 is taken here through the formula in its own OEIS entry, `A055246(n) = 1 + 6 * A005836(n)`, where
A005836 is the list of numbers with no digit 2 in base 3.  (Its original definition, by the intervals removed
in the Cantor set construction, is not formalised here.)

* `mem_iff`  : `k` is in A190640 exactly when `k = 6 * c + 2` for some `c` with no digit 2 in base 3
* `a190640`  : the `n`-th term of A190640 is the `n`-th term of A055246 plus 1 (terms counted from 0)
-/

namespace BaseNJumper.A190640

open BaseNJumper

/-- Membership in A190640: the base 3 expansion ends in 2 and contains no 1. -/
def P (k : ℕ) : Prop := k % 3 = 2 ∧ 1 ∉ Nat.digits 3 k

/-- Membership in A055246, through its formula `1 + 6 * A005836`. -/
def Q (x : ℕ) : Prop := ∃ c, 2 ∉ Nat.digits 3 c ∧ x = 6 * c + 1

/-- A number with no digit 1 in base 3 is twice a number with no digit 2. -/
theorem no_one_half : ∀ q : ℕ, 1 ∉ Nat.digits 3 q → ∃ c, 2 ∉ Nat.digits 3 c ∧ q = 2 * c := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro h
    obtain ⟨a, r, hr, rfl⟩ := exists_digit (B := 3) (by norm_num) q
    rcases Nat.eq_zero_or_pos (3 * a + r) with h0 | h0
    · exact ⟨0, by simp, by omega⟩
    · rw [digits_digit (by norm_num) a r hr h0] at h
      have hr1 : r ≠ 1 := fun e => h (by simp [e])
      have ha : 1 ∉ Nat.digits 3 a := fun e => h (by simp [e])
      obtain ⟨c', hc', rfl⟩ := ih a (by omega) ha
      have hr02 : r = 0 ∨ r = 2 := by omega
      rcases hr02 with rfl | rfl
      · refine ⟨3 * c' + 0, ?_, by omega⟩
        rcases Nat.eq_zero_or_pos (3 * c' + 0) with e | e
        · rw [e]; simp
        · rw [digits_digit (by norm_num) c' 0 (by norm_num) e]
          simp [hc']
      · refine ⟨3 * c' + 1, ?_, by omega⟩
        rw [digits_digit (by norm_num) c' 1 (by norm_num) (by omega)]
        simp [hc']

/-- Twice a number with no digit 2 in base 3 has no digit 1. -/
theorem double_no_one : ∀ c : ℕ, 2 ∉ Nat.digits 3 c → 1 ∉ Nat.digits 3 (2 * c) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro h
    obtain ⟨a, r, hr, rfl⟩ := exists_digit (B := 3) (by norm_num) c
    rcases Nat.eq_zero_or_pos (3 * a + r) with h0 | h0
    · rw [h0]; simp
    · rw [digits_digit (by norm_num) a r hr h0] at h
      have hr2 : r ≠ 2 := fun e => h (by simp [e])
      have ha : 2 ∉ Nat.digits 3 a := fun e => h (by simp [e])
      have ih' := ih a (by omega) ha
      have e : 2 * (3 * a + r) = 3 * (2 * a) + 2 * r := by ring
      rw [e, digits_digit (by norm_num) (2 * a) (2 * r) (by omega) (by omega)]
      have : 2 * r ≠ 1 := by omega
      simp only [List.mem_cons, not_or]
      exact ⟨fun e1 => this e1.symm, ih'⟩

/-- `k` is in A190640 exactly when `k = 6 * c + 2` for some `c` with no digit 2 in base 3. -/
theorem mem_iff (k : ℕ) : P k ↔ ∃ c, 2 ∉ Nat.digits 3 c ∧ k = 6 * c + 2 := by
  constructor
  · rintro ⟨hk, h1⟩
    obtain ⟨q, rfl⟩ : ∃ q, k = 3 * q + 2 := ⟨k / 3, by omega⟩
    rw [digits_digit (by norm_num) q 2 (by norm_num) (by omega)] at h1
    have hq : 1 ∉ Nat.digits 3 q := fun e => h1 (by simp [e])
    obtain ⟨c, hc, rfl⟩ := no_one_half q hq
    exact ⟨c, hc, by ring⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨by omega, ?_⟩
    have e : 6 * c + 2 = 3 * (2 * c) + 2 := by ring
    rw [e, digits_digit (by norm_num) (2 * c) 2 (by norm_num) (by omega)]
    simp only [List.mem_cons, not_or]
    exact ⟨by norm_num, double_no_one c hc⟩

/-- Shifting by one turns A190640 into A055246. -/
theorem shift_iff (i : ℕ) : P (i + 1) ↔ Q i := by
  rw [mem_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, by omega⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, by omega⟩

/-- A190640 is infinite. -/
theorem infinite_P : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨6 * expand 3 2 a + 2, ?_, ?_⟩
  · show P (6 * expand 3 2 a + 2)
    rw [mem_iff]
    refine ⟨expand 3 2 a, ?_, rfl⟩
    intro h2
    have := digitsBelow_expand (B := 3) (N := 2) (by norm_num) (by norm_num) a 2 h2
    omega
  · have h1 := reinterpret_expand (B := 3) (N := 2) (by norm_num) (by norm_num) a
    have h2 := reinterpret_le (B := 3) (N := 2) (by norm_num) (expand 3 2 a)
    omega

/-- The conjecture in the OEIS entry: the `n`-th term of A190640 is the `n`-th term of A055246 plus 1. -/
theorem a190640 (n : ℕ) : Nat.nth P n = Nat.nth Q n + 1 := by
  have hf : StrictMono (fun i : ℕ => i + 1) := fun a b h => Nat.add_lt_add_right h 1
  have h0 : ∀ k, P k → k ∈ Set.range (fun i : ℕ => i + 1) := by
    rintro k ⟨hk, _⟩
    exact ⟨k - 1, by show k - 1 + 1 = k; omega⟩
  have h := Nat.nth_comp_of_strictMono (p := P) (n := n) hf h0
    (fun hfi => absurd hfi infinite_P)
  have hPQ : (fun i : ℕ => P (i + 1)) = Q := funext fun i => propext (shift_iff i)
  rw [hPQ] at h
  exact h.symm

end BaseNJumper.A190640
