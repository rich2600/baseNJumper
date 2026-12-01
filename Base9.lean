/-
Copyright 2026 Rich Wagner (GitHub: rich2600).
Licensed under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib

/-!
# Base 9 reading of a decimal numeral

`Base9.reinterpret n` takes the decimal digits of `n` and reads them as a base 9 numeral:
`371 ↦ 3 * 81 + 7 * 9 + 1 = 307`.

Main results (all for natural numbers):

* `reinterpret_le`           : the reading never exceeds `n`
* `tenth_drop`               : it loses at least a tenth: `reinterpret n + n / 10 ≤ n`
* `reinterpret_lt`           : for `10 ≤ n` it is strictly smaller
* `pow_bound`                : a number below `10 ^ (k + 1)` keeps at least `(9 / 10) ^ k` of its value
* `reinterpret_lt_of_lt`     : on numbers with no digit 9 the reading is strictly increasing
* `reinterpret_expand`, `expand_reinterpret` : on those numbers it is a bijection onto `ℕ`,
  with inverse `expand` (write `k` in base 9, read the digits in base 10)
* `collision_19_20`          : with a digit 9 allowed it is not injective

The file avoids string literals and `#` commands so that its lemmas can be pasted into other files.
-/

namespace Base9

/-- Read the decimal digits of `n` as a base 9 numeral. -/
def reinterpret (n : ℕ) : ℕ := Nat.ofDigits 9 (Nat.digits 10 n)

/-- Write `k` in base 9 and read the digits as a decimal numeral. -/
def expand (k : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 9 k)

/-- `n` has no decimal digit 9. -/
def NineFree (n : ℕ) : Prop := ∀ d ∈ Nat.digits 10 n, d ≠ 9

@[simp] theorem reinterpret_zero : reinterpret 0 = 0 := by simp [reinterpret]

/-- Peeling off the last decimal digit. -/
theorem reinterpret_digit (q r : ℕ) (hr : r < 10) :
    reinterpret (10 * q + r) = r + 9 * reinterpret q := by
  rcases Nat.eq_zero_or_pos (10 * q + r) with h | h
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0; simp
  · unfold reinterpret
    rw [Nat.digits_def' (by norm_num) h]
    have h1 : (10 * q + r) % 10 = r := by omega
    have h2 : (10 * q + r) / 10 = q := by omega
    rw [h1, h2]
    simp [Nat.ofDigits_cons]

/-- Every natural number is `10 * q + r` with `r < 10`. -/
theorem exists_digit (n : ℕ) : ∃ q r, r < 10 ∧ n = 10 * q + r :=
  ⟨n / 10, n % 10, Nat.mod_lt _ (by norm_num), by omega⟩

/-- The worked example: `371` read in base 9 is `3 * 81 + 7 * 9 + 1 = 307`. -/
theorem example_371 : reinterpret 371 = 307 := by
  have h1 : reinterpret 3 = 3 := by simpa using reinterpret_digit 0 3 (by norm_num)
  have h2 : reinterpret 37 = 34 := by
    have := reinterpret_digit 3 7 (by norm_num); rw [h1] at this; simpa using this
  have := reinterpret_digit 37 1 (by norm_num); rw [h2] at this; simpa using this

/-- The reading never exceeds the number. -/
theorem reinterpret_le (n : ℕ) : reinterpret n ≤ n := by
  unfold reinterpret
  calc Nat.ofDigits 9 (Nat.digits 10 n) ≤ Nat.ofDigits 10 (Nat.digits 10 n) :=
        Nat.ofDigits_monotone _ (by norm_num)
    _ = n := Nat.ofDigits_digits 10 n

/-- The reading loses at least a tenth of the number (rounded down). -/
theorem tenth_drop (n : ℕ) : reinterpret n + n / 10 ≤ n := by
  obtain ⟨q, r, hr, rfl⟩ := exists_digit n
  rw [reinterpret_digit q r hr]
  have := reinterpret_le q
  omega

/-- From 10 on the reading is strictly smaller. -/
theorem reinterpret_lt {n : ℕ} (h : 10 ≤ n) : reinterpret n < n := by
  have := tenth_drop n
  omega

/-- A single digit is unchanged. -/
theorem reinterpret_of_lt_ten {n : ℕ} (h : n < 10) : reinterpret n = n := by
  simpa using reinterpret_digit 0 n h

/-- A number below `10 ^ (k + 1)` keeps at least `(9 / 10) ^ k` of its value. -/
theorem pow_bound (k : ℕ) : ∀ n, n < 10 ^ (k + 1) → 9 ^ k * n ≤ 10 ^ k * reinterpret n := by
  induction k with
  | zero =>
    intro n hn
    rw [reinterpret_of_lt_ten (by simpa using hn)]
    simp
  | succ k ih =>
    intro n hn
    obtain ⟨q, r, hr, rfl⟩ := exists_digit n
    rw [reinterpret_digit q r hr]
    have hq : q < 10 ^ (k + 1) := by
      rw [pow_succ] at hn; omega
    have h1 := ih q hq
    have h9 : 9 ^ k ≤ 10 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have h2 : 9 ^ k * r ≤ 10 ^ k * r := Nat.mul_le_mul_right r h9
    calc 9 ^ (k + 1) * (10 * q + r) = 90 * (9 ^ k * q) + 9 * (9 ^ k * r) := by ring
      _ ≤ 90 * (10 ^ k * reinterpret q) + 10 * (10 ^ k * r) := by omega
      _ = 10 ^ (k + 1) * (r + 9 * reinterpret q) := by ring

/-- Peeling a digit off the no-9 condition. -/
theorem nineFree_digit (q r : ℕ) (hr : r < 10) :
    NineFree (10 * q + r) ↔ r ≠ 9 ∧ NineFree q := by
  rcases Nat.eq_zero_or_pos (10 * q + r) with h | h
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0; simp [NineFree]
  · unfold NineFree
    rw [Nat.digits_def' (by norm_num) h]
    have h1 : (10 * q + r) % 10 = r := by omega
    have h2 : (10 * q + r) / 10 = q := by omega
    rw [h1, h2]
    simp

/-- On numbers with no digit 9 the reading is strictly increasing. -/
theorem reinterpret_lt_of_lt : ∀ n m : ℕ, NineFree m → NineFree n → m < n →
    reinterpret m < reinterpret n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm hn hlt
    obtain ⟨a, b, hb, rfl⟩ := exists_digit m
    obtain ⟨c, d, hd, rfl⟩ := exists_digit n
    obtain ⟨hb9, ha⟩ := (nineFree_digit a b hb).mp hm
    obtain ⟨hd9, hc⟩ := (nineFree_digit c d hd).mp hn
    rw [reinterpret_digit a b hb, reinterpret_digit c d hd]
    rcases Nat.lt_or_ge a c with hac | hac
    · have := ih c (by omega) a ha hc hac
      omega
    · have hac' : a = c := by omega
      subst hac'
      omega

/-- On numbers with no digit 9 the reading is injective. -/
theorem reinterpret_injective {m n : ℕ} (hm : NineFree m) (hn : NineFree n)
    (h : reinterpret m = reinterpret n) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have := reinterpret_lt_of_lt n m hm hn hlt; omega
  · exact heq
  · have := reinterpret_lt_of_lt m n hn hm hgt; omega

/-- With a digit 9 allowed the reading is not injective: 19 and 20 both give 18. -/
theorem collision_19_20 : reinterpret 19 = reinterpret 20 := by
  have h1 : reinterpret 1 = 1 := reinterpret_of_lt_ten (by norm_num)
  have h2 : reinterpret 2 = 2 := reinterpret_of_lt_ten (by norm_num)
  have a := reinterpret_digit 1 9 (by norm_num)
  have b := reinterpret_digit 2 0 (by norm_num)
  rw [h1] at a; rw [h2] at b
  simp at a b
  rw [a, b]

/-- The decimal digits of `expand k` are the base 9 digits of `k`. -/
theorem digits_expand (k : ℕ) : Nat.digits 10 (expand k) = Nat.digits 9 k := by
  unfold expand
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro l hl
    have := Nat.digits_lt_base (by norm_num : 1 < 9) hl
    omega
  · intro h
    exact Nat.getLast_digit_ne_zero 9 (Nat.digits_ne_nil_iff_ne_zero.mp h)

/-- `expand k` has no digit 9. -/
theorem nineFree_expand (k : ℕ) : NineFree (expand k) := by
  intro d hd
  rw [digits_expand] at hd
  have := Nat.digits_lt_base (by norm_num : 1 < 9) hd
  omega

/-- Every natural number is the reading of a number with no digit 9. -/
theorem reinterpret_expand (k : ℕ) : reinterpret (expand k) = k := by
  unfold reinterpret
  rw [digits_expand]
  exact Nat.ofDigits_digits 9 k

/-- On numbers with no digit 9, `expand` undoes the reading. -/
theorem expand_reinterpret {n : ℕ} (hn : NineFree n) : expand (reinterpret n) = n :=
  reinterpret_injective (nineFree_expand _) hn (reinterpret_expand _)

/-- The base 9 lemma: for a number `n ≥ 10` below `10 ^ (k + 1)`, the base 9 reading of its decimal digits
is strictly smaller, loses at least a tenth, and keeps at least `(9 / 10) ^ k`. -/
theorem base9_lemma (k n : ℕ) (h10 : 10 ≤ n) (hk : n < 10 ^ (k + 1)) :
    reinterpret n < n ∧ reinterpret n + n / 10 ≤ n ∧ 9 ^ k * n ≤ 10 ^ k * reinterpret n :=
  ⟨reinterpret_lt h10, tenth_drop n, pow_bound k n hk⟩

end Base9
