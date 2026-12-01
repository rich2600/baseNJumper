/-
Copyright 2026 Rich Wagner (GitHub: rich2600).
Licensed under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib

/-!
# baseNJumper: reading a base `B` numeral in a smaller base `N`

`BaseNJumper.reinterpret B N n` takes the base `B` digits of `n` and reads them as a base `N` numeral.
With `B = 10`:  `371` read in base 9 is `307`, in base 8 it is `249`.

Throughout `B` is the base the number is written in (`1 < B`) and `N ≤ B` is the base it is read in.

Main results:

* `reinterpret_digit`     : peeling off the last digit
* `reinterpret_le`        : the reading never exceeds `n`
* `reinterpret_mono_base` : a smaller reading base gives a smaller (or equal) value
* `drop`                  : it loses at least `(B - N) * (n / B)`
* `reinterpret_lt`        : for `N < B` and `B ≤ n` it is strictly smaller
* `pow_bound`             : a number below `B ^ (k + 1)` keeps at least `(N / B) ^ k` of its value
* `reinterpret_lt_of_lt`  : on numbers whose digits are all below `N` the reading is strictly increasing
* `reinterpret_expand`, `expand_reinterpret` : on those numbers it is a bijection onto `ℕ`
* `jump`, `jump_le`       : the jumper reads `n` in the smallest base its digits allow, and that is the
                            smallest of all permitted readings
* `base9_lemma`           : the decimal, base 9 special case

The file avoids string literals and `#` commands so that its lemmas can be pasted into other files.
-/

namespace BaseNJumper

/-- Read the base `B` digits of `n` as a base `N` numeral. -/
def reinterpret (B N n : ℕ) : ℕ := Nat.ofDigits N (Nat.digits B n)

/-- Write `k` in base `N` and read the digits as a base `B` numeral. -/
def expand (B N k : ℕ) : ℕ := Nat.ofDigits B (Nat.digits N k)

/-- Every base `B` digit of `n` is below `N`. -/
def DigitsBelow (B N n : ℕ) : Prop := ∀ d ∈ Nat.digits B n, d < N

/-- The smallest base in which the base `B` digits of `n` can be read: largest digit plus one. -/
def minBase (B n : ℕ) : ℕ := (Nat.digits B n).foldr max 0 + 1

/-- The jumper: read `n` in the smallest base its digits allow. -/
def jump (B n : ℕ) : ℕ := reinterpret B (minBase B n) n

@[simp] theorem reinterpret_zero (B N : ℕ) : reinterpret B N 0 = 0 := by simp [reinterpret]

/-- Every natural number is `B * q + r` with `r < B`. -/
theorem exists_digit {B : ℕ} (hB : 1 < B) (n : ℕ) : ∃ q r, r < B ∧ n = B * q + r :=
  ⟨n / B, n % B, Nat.mod_lt _ (by omega), (Nat.div_add_mod n B).symm⟩

/-- The base `B` digits of `B * q + r`. -/
theorem digits_digit {B : ℕ} (hB : 1 < B) (q r : ℕ) (hr : r < B) (h : 0 < B * q + r) :
    Nat.digits B (B * q + r) = r :: Nat.digits B q := by
  rw [Nat.digits_def' hB h]
  have h1 : (B * q + r) % B = r := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
  have h2 : (B * q + r) / B = q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  rw [h1, h2]

/-- Peeling off the last digit. -/
theorem reinterpret_digit {B : ℕ} (hB : 1 < B) (N q r : ℕ) (hr : r < B) :
    reinterpret B N (B * q + r) = r + N * reinterpret B N q := by
  rcases Nat.eq_zero_or_pos (B * q + r) with h | h
  · have hq : q = 0 := by
      rcases Nat.eq_zero_or_pos q with hq | hq
      · exact hq
      · have : B * 1 ≤ B * q := Nat.mul_le_mul_left B hq
        omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0; simp
  · unfold reinterpret
    rw [digits_digit hB q r hr h]
    simp [Nat.ofDigits_cons]

/-- The reading never exceeds the number. -/
theorem reinterpret_le {B N : ℕ} (hNB : N ≤ B) (n : ℕ) : reinterpret B N n ≤ n := by
  unfold reinterpret
  calc Nat.ofDigits N (Nat.digits B n) ≤ Nat.ofDigits B (Nat.digits B n) :=
        Nat.ofDigits_monotone _ hNB
    _ = n := Nat.ofDigits_digits B n

/-- A smaller reading base gives a smaller or equal value. -/
theorem reinterpret_mono_base (B : ℕ) {N M : ℕ} (h : N ≤ M) (n : ℕ) :
    reinterpret B N n ≤ reinterpret B M n :=
  Nat.ofDigits_monotone _ h

/-- The reading loses at least `(B - N) * (n / B)`. -/
theorem drop {B N : ℕ} (hB : 1 < B) (hNB : N ≤ B) (n : ℕ) :
    reinterpret B N n + (B - N) * (n / B) ≤ n := by
  obtain ⟨q, r, hr, rfl⟩ := exists_digit hB n
  rw [reinterpret_digit hB N q r hr]
  have h2 : (B * q + r) / B = q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  rw [h2]
  have h1 : N * reinterpret B N q ≤ N * q := Nat.mul_le_mul_left N (reinterpret_le hNB q)
  have h3 : N * q + (B - N) * q = B * q := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- For `N < B` and `B ≤ n` the reading is strictly smaller. -/
theorem reinterpret_lt {B N n : ℕ} (hB : 1 < B) (hNB : N < B) (h : B ≤ n) :
    reinterpret B N n < n := by
  have h1 := drop hB (le_of_lt hNB) n
  have h2 : 1 ≤ n / B := (Nat.one_le_div_iff (by omega)).mpr h
  have h3 : 1 * 1 ≤ (B - N) * (n / B) := Nat.mul_le_mul (by omega) h2
  omega

/-- A single digit is unchanged. -/
theorem reinterpret_of_lt {B : ℕ} (hB : 1 < B) (N : ℕ) {n : ℕ} (h : n < B) :
    reinterpret B N n = n := by
  simpa using reinterpret_digit hB N 0 n h

/-- A number below `B ^ (k + 1)` keeps at least `(N / B) ^ k` of its value. -/
theorem pow_bound {B N : ℕ} (hB : 1 < B) (hNB : N ≤ B) (k : ℕ) :
    ∀ n, n < B ^ (k + 1) → N ^ k * n ≤ B ^ k * reinterpret B N n := by
  induction k with
  | zero =>
    intro n hn
    rw [reinterpret_of_lt hB N (by simpa using hn)]
    simp
  | succ k ih =>
    intro n hn
    obtain ⟨q, r, hr, rfl⟩ := exists_digit hB n
    rw [reinterpret_digit hB N q r hr]
    have hq : q < B ^ (k + 1) := by
      by_contra hcon
      have h1 : B ^ (k + 1) ≤ q := Nat.le_of_not_lt hcon
      have h2 : B * B ^ (k + 1) ≤ B * q := Nat.mul_le_mul_left B h1
      have h3 : B ^ (k + 1 + 1) = B * B ^ (k + 1) := by ring
      omega
    have h1 := ih q hq
    have hpow : N ^ k ≤ B ^ k := Nat.pow_le_pow_left hNB k
    have h2 : N ^ (k + 1) * r ≤ B ^ (k + 1) * r :=
      Nat.mul_le_mul_right r (Nat.pow_le_pow_left hNB (k + 1))
    have h3 : N * B * (N ^ k * q) ≤ N * B * (B ^ k * reinterpret B N q) :=
      Nat.mul_le_mul_left _ h1
    calc N ^ (k + 1) * (B * q + r) = N * B * (N ^ k * q) + N ^ (k + 1) * r := by ring
      _ ≤ N * B * (B ^ k * reinterpret B N q) + B ^ (k + 1) * r := Nat.add_le_add h3 h2
      _ = B ^ (k + 1) * (r + N * reinterpret B N q) := by ring

/-- Peeling a digit off the digit condition. -/
theorem digitsBelow_digit {B : ℕ} (hB : 1 < B) {N : ℕ} (hN : 0 < N) (q r : ℕ) (hr : r < B) :
    DigitsBelow B N (B * q + r) ↔ r < N ∧ DigitsBelow B N q := by
  rcases Nat.eq_zero_or_pos (B * q + r) with h | h
  · have hq : q = 0 := by
      rcases Nat.eq_zero_or_pos q with hq | hq
      · exact hq
      · have : B * 1 ≤ B * q := Nat.mul_le_mul_left B hq
        omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0; simp [DigitsBelow, hN]
  · unfold DigitsBelow
    rw [digits_digit hB q r hr h]
    simp

/-- On numbers whose digits are all below `N` the reading is strictly increasing. -/
theorem reinterpret_lt_of_lt {B : ℕ} (hB : 1 < B) {N : ℕ} (hN : 0 < N) :
    ∀ n m : ℕ, DigitsBelow B N m → DigitsBelow B N n → m < n →
      reinterpret B N m < reinterpret B N n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm hn hlt
    obtain ⟨a, b, hb, rfl⟩ := exists_digit hB m
    obtain ⟨c, d, hd, rfl⟩ := exists_digit hB n
    obtain ⟨hbN, ha⟩ := (digitsBelow_digit hB hN a b hb).mp hm
    obtain ⟨hdN, hc⟩ := (digitsBelow_digit hB hN c d hd).mp hn
    rw [reinterpret_digit hB N a b hb, reinterpret_digit hB N c d hd]
    rcases Nat.lt_trichotomy a c with hac | hac | hac
    · have hcpos : c < B * c + d := by
        have : 2 * c ≤ B * c := Nat.mul_le_mul_right c hB
        omega
      have h1 := ih c hcpos a ha hc hac
      have h2 : N * (reinterpret B N a + 1) ≤ N * reinterpret B N c := Nat.mul_le_mul_left N h1
      have h3 : N * (reinterpret B N a + 1) = N * reinterpret B N a + N := by ring
      omega
    · subst hac
      omega
    · have h1 : B * (c + 1) ≤ B * a := Nat.mul_le_mul_left B hac
      have h2 : B * (c + 1) = B * c + B := by ring
      omega

/-- On numbers whose digits are all below `N` the reading is injective. -/
theorem reinterpret_injective {B : ℕ} (hB : 1 < B) {N : ℕ} (hN : 0 < N) {m n : ℕ}
    (hm : DigitsBelow B N m) (hn : DigitsBelow B N n)
    (h : reinterpret B N m = reinterpret B N n) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have := reinterpret_lt_of_lt hB hN n m hm hn hlt; omega
  · exact heq
  · have := reinterpret_lt_of_lt hB hN m n hn hm hgt; omega

/-- The base `B` digits of `expand B N k` are the base `N` digits of `k`. -/
theorem digits_expand {B N : ℕ} (hN : 1 < N) (hNB : N ≤ B) (k : ℕ) :
    Nat.digits B (expand B N k) = Nat.digits N k := by
  unfold expand
  apply Nat.digits_ofDigits B (by omega)
  · intro l hl
    have := Nat.digits_lt_base hN hl
    omega
  · intro h
    exact Nat.getLast_digit_ne_zero N (Nat.digits_ne_nil_iff_ne_zero.mp h)

/-- `expand B N k` has all its base `B` digits below `N`. -/
theorem digitsBelow_expand {B N : ℕ} (hN : 1 < N) (hNB : N ≤ B) (k : ℕ) :
    DigitsBelow B N (expand B N k) := by
  intro d hd
  rw [digits_expand hN hNB] at hd
  exact Nat.digits_lt_base hN hd

/-- Every natural number is the reading of a number whose digits are below `N`. -/
theorem reinterpret_expand {B N : ℕ} (hN : 1 < N) (hNB : N ≤ B) (k : ℕ) :
    reinterpret B N (expand B N k) = k := by
  unfold reinterpret
  rw [digits_expand hN hNB]
  exact Nat.ofDigits_digits N k

/-- On numbers whose digits are below `N`, `expand` undoes the reading. -/
theorem expand_reinterpret {B N : ℕ} (hN : 1 < N) (hNB : N ≤ B) {n : ℕ}
    (hn : DigitsBelow B N n) : expand B N (reinterpret B N n) = n :=
  reinterpret_injective (by omega) (by omega) (digitsBelow_expand hN hNB _) hn
    (reinterpret_expand hN hNB _)

/-- A list has all entries below `N` exactly when its largest entry plus one is at most `N`. -/
theorem forall_lt_iff_foldr_max (L : List ℕ) {N : ℕ} (hN : 0 < N) :
    (∀ d ∈ L, d < N) ↔ L.foldr max 0 + 1 ≤ N := by
  induction L with
  | nil => simp; omega
  | cons a L ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.foldr_cons]
    rw [ih]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.le_total a (L.foldr max 0) with h | h
      · rw [Nat.max_eq_right h]; exact h2
      · rw [Nat.max_eq_left h]; omega
    · intro h
      have h1 : a ≤ max a (L.foldr max 0) := Nat.le_max_left _ _
      have h2 : L.foldr max 0 ≤ max a (L.foldr max 0) := Nat.le_max_right _ _
      constructor <;> omega

/-- The digits of `n` are below `N` exactly when `minBase B n ≤ N`. -/
theorem digitsBelow_iff_minBase_le (B n : ℕ) {N : ℕ} (hN : 0 < N) :
    DigitsBelow B N n ↔ minBase B n ≤ N :=
  forall_lt_iff_foldr_max _ hN

/-- The digits of `n` are below its own `minBase`. -/
theorem digitsBelow_minBase (B n : ℕ) : DigitsBelow B (minBase B n) n :=
  (digitsBelow_iff_minBase_le B n (by unfold minBase; omega)).mpr (le_refl _)

/-- The jumper gives the smallest of all permitted readings. -/
theorem jump_le {B N n : ℕ} (hN : 0 < N) (h : DigitsBelow B N n) : jump B n ≤ reinterpret B N n :=
  reinterpret_mono_base B ((digitsBelow_iff_minBase_le B n hN).mp h) n

/-- The jumper never exceeds the number, as soon as the number is written in a real base. -/
theorem jump_le_self {B : ℕ} (hB : 1 < B) (n : ℕ) : jump B n ≤ n := by
  have h : DigitsBelow B B n := fun d hd => Nat.digits_lt_base hB hd
  calc jump B n ≤ reinterpret B B n := jump_le (by omega) h
    _ ≤ n := reinterpret_le (le_refl B) n

/-- Worked examples in base ten: `371` read in base 9 is `307`, and in base 8 it is `249`. -/
theorem example_371_base9 : reinterpret 10 9 371 = 307 := by
  have h1 : reinterpret 10 9 3 = 3 := reinterpret_of_lt (by norm_num) 9 (by norm_num)
  have h2 := reinterpret_digit (B := 10) (by norm_num) 9 3 7 (by norm_num)
  rw [h1] at h2
  have h3 := reinterpret_digit (B := 10) (by norm_num) 9 37 1 (by norm_num)
  norm_num at h2 h3
  rw [h2] at h3
  simpa using h3

theorem example_371_base8 : reinterpret 10 8 371 = 249 := by
  have h1 : reinterpret 10 8 3 = 3 := reinterpret_of_lt (by norm_num) 8 (by norm_num)
  have h2 := reinterpret_digit (B := 10) (by norm_num) 8 3 7 (by norm_num)
  rw [h1] at h2
  have h3 := reinterpret_digit (B := 10) (by norm_num) 8 37 1 (by norm_num)
  norm_num at h2 h3
  rw [h2] at h3
  simpa using h3

/-- The general lemma: for `N < B`, a number `n ≥ B` below `B ^ (k + 1)` read in base `N` is strictly
smaller, loses at least `(B - N) * (n / B)`, and keeps at least `(N / B) ^ k`. -/
theorem baseN_lemma {B N : ℕ} (hB : 1 < B) (hNB : N < B) (k n : ℕ) (hn : B ≤ n) (hk : n < B ^ (k + 1)) :
    reinterpret B N n < n ∧ reinterpret B N n + (B - N) * (n / B) ≤ n ∧
      N ^ k * n ≤ B ^ k * reinterpret B N n :=
  ⟨reinterpret_lt hB hNB hn, drop hB (le_of_lt hNB) n, pow_bound hB (le_of_lt hNB) k n hk⟩

/-- The decimal, base 9 case: at least a tenth is lost, at least `(9 / 10) ^ k` is kept. -/
theorem base9_lemma (k n : ℕ) (h10 : 10 ≤ n) (hk : n < 10 ^ (k + 1)) :
    reinterpret 10 9 n < n ∧ reinterpret 10 9 n + n / 10 ≤ n ∧
      9 ^ k * n ≤ 10 ^ k * reinterpret 10 9 n := by
  have h := baseN_lemma (B := 10) (N := 9) (by norm_num) (by norm_num) k n h10 hk
  simpa using h

end BaseNJumper
