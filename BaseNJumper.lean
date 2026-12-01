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

/-! ## Extension 1: an arbitrary set of allowed digits

`DigitsIn B S n` says every base `B` digit of `n` satisfies `S`.  `reinterpretWith f B N n` replaces each
digit `d` by `f d` and reads the result in base `N`.  With `f` the rank of a digit inside the allowed set this
covers sets that are not an initial segment, such as digits 0 and 2 in base 3, or no digit 0. -/

/-- Every base `B` digit of `n` satisfies `S`. -/
def DigitsIn (B : ℕ) (S : ℕ → Prop) (n : ℕ) : Prop := ∀ d ∈ Nat.digits B n, S d

/-- Replace each base `B` digit `d` of `n` by `f d` and read the result in base `N`. -/
def reinterpretWith (f : ℕ → ℕ) (B N n : ℕ) : ℕ := Nat.ofDigits N ((Nat.digits B n).map f)

@[simp] theorem reinterpretWith_zero (f : ℕ → ℕ) (B N : ℕ) : reinterpretWith f B N 0 = 0 := by
  simp [reinterpretWith]

/-- Peeling off the last digit of a positive number. -/
theorem reinterpretWith_digit {B : ℕ} (hB : 1 < B) (f : ℕ → ℕ) (N q r : ℕ) (hr : r < B)
    (h : 0 < B * q + r) :
    reinterpretWith f B N (B * q + r) = f r + N * reinterpretWith f B N q := by
  unfold reinterpretWith
  rw [digits_digit hB q r hr h]
  simp [Nat.ofDigits_cons]

/-- Peeling a digit off the digit-set condition. -/
theorem digitsIn_digit {B : ℕ} (hB : 1 < B) (S : ℕ → Prop) (q r : ℕ) (hr : r < B)
    (h : 0 < B * q + r) : DigitsIn B S (B * q + r) ↔ S r ∧ DigitsIn B S q := by
  unfold DigitsIn
  rw [digits_digit hB q r hr h]
  simp

/-- With the identity relabelling this is the plain reading. -/
theorem reinterpretWith_id (B N n : ℕ) : reinterpretWith id B N n = reinterpret B N n := by
  simp [reinterpretWith, reinterpret]

/-- `DigitsBelow` is the digit-set condition for an initial segment. -/
theorem digitsBelow_iff_digitsIn (B N n : ℕ) : DigitsBelow B N n ↔ DigitsIn B (fun d => d < N) n :=
  Iff.rfl

/-- On numbers whose digits lie in `S`, the relabelled reading is strictly increasing, provided the
relabelling `f` is strictly increasing on `S`, is positive on the nonzero allowed digits, and its values on
`S` spread over less than `N`. -/
theorem reinterpretWith_lt_of_lt {B : ℕ} (hB : 1 < B) {N : ℕ} (S : ℕ → Prop) (f : ℕ → ℕ)
    (hmono : ∀ d e, S d → S e → d < e → f d < f e)
    (hpos : ∀ d, S d → d ≠ 0 → 0 < f d)
    (hspread : ∀ d e, S d → S e → f d < f e + N) :
    ∀ n m : ℕ, DigitsIn B S m → DigitsIn B S n → m < n →
      reinterpretWith f B N m < reinterpretWith f B N n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm hn hlt
    obtain ⟨c, d, hd, rfl⟩ := exists_digit hB n
    have hnpos : 0 < B * c + d := by omega
    obtain ⟨hdS, hc⟩ := (digitsIn_digit hB S c d hd hnpos).mp hn
    rw [reinterpretWith_digit hB f N c d hd hnpos]
    have hcl : 0 < c → c < B * c + d := by
      intro h0
      have : 2 * c ≤ B * c := Nat.mul_le_mul_right c hB
      omega
    have h0S : DigitsIn B S 0 := by intro x hx; simp at hx
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      rw [reinterpretWith_zero]
      rcases Nat.eq_zero_or_pos c with hc0 | hc0
      · subst hc0
        have hd0 : d ≠ 0 := by omega
        have := hpos d hdS hd0
        omega
      · have h1 := ih c (hcl hc0) 0 h0S hc hc0
        rw [reinterpretWith_zero] at h1
        have hN : 0 < N := by
          have := hspread d d hdS hdS
          omega
        have : 0 < N * reinterpretWith f B N c := Nat.mul_pos hN h1
        omega
    · obtain ⟨a, b, hb, rfl⟩ := exists_digit hB m
      obtain ⟨hbS, ha⟩ := (digitsIn_digit hB S a b hb hm0).mp hm
      rw [reinterpretWith_digit hB f N a b hb hm0]
      rcases Nat.lt_trichotomy a c with hac | hac | hac
      · have h1 := ih c (hcl (by omega)) a ha hc hac
        have h2 : N * (reinterpretWith f B N a + 1) ≤ N * reinterpretWith f B N c :=
          Nat.mul_le_mul_left N h1
        have h3 : N * (reinterpretWith f B N a + 1) = N * reinterpretWith f B N a + N := by ring
        have h4 := hspread b d hbS hdS
        omega
      · subst hac
        have := hmono b d hbS hdS (by omega)
        omega
      · have h1 : B * (c + 1) ≤ B * a := Nat.mul_le_mul_left B hac
        have h2 : B * (c + 1) = B * c + B := by ring
        omega

/-- The relabelled reading is injective on numbers whose digits lie in `S`. -/
theorem reinterpretWith_injective {B : ℕ} (hB : 1 < B) {N : ℕ} (S : ℕ → Prop) (f : ℕ → ℕ)
    (hmono : ∀ d e, S d → S e → d < e → f d < f e)
    (hpos : ∀ d, S d → d ≠ 0 → 0 < f d)
    (hspread : ∀ d e, S d → S e → f d < f e + N) {m n : ℕ}
    (hm : DigitsIn B S m) (hn : DigitsIn B S n)
    (h : reinterpretWith f B N m = reinterpretWith f B N n) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have := reinterpretWith_lt_of_lt hB S f hmono hpos hspread n m hm hn hlt; omega
  · exact heq
  · have := reinterpretWith_lt_of_lt hB S f hmono hpos hspread m n hn hm hgt; omega

/-- Example: numbers with no digit 0 in base ten, read in base 9 with the digits unchanged
(bijective base 9), keep their order. -/
theorem zeroless_decimal_lt_of_lt (m n : ℕ) (hm : DigitsIn 10 (fun d => d ≠ 0 ∧ d < 10) m)
    (hn : DigitsIn 10 (fun d => d ≠ 0 ∧ d < 10) n) (h : m < n) :
    reinterpretWith id 10 9 m < reinterpretWith id 10 9 n :=
  reinterpretWith_lt_of_lt (B := 10) (by norm_num) (fun d => d ≠ 0 ∧ d < 10) id
    (fun d e _ _ h => h) (fun d _ h0 => Nat.pos_of_ne_zero h0)
    (fun d e hd he => by simp only [id]; omega) n m hm hn h

/-- Example: numbers with only the digits 0 and 2 in base 3 (the Cantor numbers), with each digit
halved and read in base 2, keep their order. -/
theorem cantor_lt_of_lt (m n : ℕ) (hm : DigitsIn 3 (fun d => d = 0 ∨ d = 2) m)
    (hn : DigitsIn 3 (fun d => d = 0 ∨ d = 2) n) (h : m < n) :
    reinterpretWith (fun d => d / 2) 3 2 m < reinterpretWith (fun d => d / 2) 3 2 n :=
  reinterpretWith_lt_of_lt (B := 3) (by norm_num) (fun d => d = 0 ∨ d = 2) (fun d => d / 2)
    (fun d e hd he h => by rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> simp_all)
    (fun d hd h0 => by rcases hd with rfl | rfl <;> simp_all)
    (fun d e hd he => by rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> simp) n m hm hn h

/-! ## Extension 2: the no-carry criterion for central binomial coefficients

A prime `p` does not divide `C(2n, n)` exactly when every base `p` digit `d` of `n` has `2 * d < p`
(Kummer: no carry when `n` is added to itself in base `p`).  The proof uses the theorem of Lucas. -/

/-- A prime `p` does not divide `C(2r, r)` when `2 * r < p`. -/
theorem not_dvd_choose_small {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 2 * r < p) :
    ¬ p ∣ (2 * r).choose r := by
  intro h
  have h1 : (2 * r).choose r ∣ (2 * r).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * r) (k := r) (by omega)
    exact ⟨r.factorial * (2 * r - r).factorial, by rw [← this]; ring⟩
  have h2 : p ∣ (2 * r).factorial := dvd_trans h h1
  have h3 := (Nat.Prime.dvd_factorial hp).mp h2
  omega

/-- The no-carry criterion: a prime `p` does not divide `C(2n, n)` exactly when every base `p` digit
`d` of `n` has `2 * d < p`. -/
theorem not_dvd_centralBinom_iff {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, ¬ p ∣ (2 * n).choose n ↔ ∀ d ∈ Nat.digits p n, 2 * d < p := by
  have hp1 : 1 < p := hp.one_lt
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨q, r, hr, rfl⟩ := exists_digit hp1 n
    rcases Nat.eq_zero_or_pos (p * q + r) with h0 | h0
    · rw [h0]
      simp
      omega
    · rw [digits_digit hp1 q r hr h0]
      have hmod : (p * q + r) % p = r := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
      have hdiv : (p * q + r) / p = q := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
      have hq : q < p * q + r := by
        rcases Nat.eq_zero_or_pos q with e | e
        · omega
        · have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp1
          omega
      have lucas := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (2 * (p * q + r)) (p * q + r) p _
      rw [hmod, hdiv] at lucas
      rcases Nat.lt_or_ge (2 * r) p with hsmall | hbig
      · have e1 : 2 * (p * q + r) = p * (2 * q) + 2 * r := by ring
        have hm2 : (2 * (p * q + r)) % p = 2 * r := by
          rw [e1, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hsmall
        have hd2 : (2 * (p * q + r)) / p = 2 * q := by
          rw [e1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsmall, Nat.add_zero]
        rw [hm2, hd2] at lucas
        have key : p ∣ (2 * (p * q + r)).choose (p * q + r) ↔ p ∣ (2 * q).choose q := by
          rw [lucas.dvd_iff (dvd_refl p)]
          constructor
          · intro h
            rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
            · exact absurd h1 (not_dvd_choose_small hp hsmall)
            · exact h1
          · intro h
            exact Dvd.dvd.mul_left h _
        rw [key, ih q hq]
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · intro h
          exact ⟨hsmall, h⟩
        · intro h
          exact h.2
      · have e0 : 2 * (p * q + r) = p * (2 * q) + 2 * r := by ring
        have e2 : p * (2 * q + 1) = p * (2 * q) + p := by ring
        have e1 : 2 * (p * q + r) = p * (2 * q + 1) + (2 * r - p) := by omega
        have hlt : 2 * r - p < p := by omega
        have hm2 : (2 * (p * q + r)) % p = 2 * r - p := by
          rw [e1, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hlt
        rw [hm2] at lucas
        have hz : (2 * r - p).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz, Nat.zero_mul] at lucas
        have hdvd : p ∣ (2 * (p * q + r)).choose (p * q + r) :=
          (lucas.dvd_iff (dvd_refl p)).mpr (dvd_zero p)
        constructor
        · intro h
          exact absurd hdvd h
        · intro h
          have := h r (by simp)
          omega

/-- The same criterion with the predicate of this library: `p` does not divide `C(2n, n)` exactly when
the base `p` digits of `n` are all below `(p + 1) / 2`. -/
theorem not_dvd_centralBinom_iff_digitsBelow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ p ∣ n.centralBinom ↔ DigitsBelow p ((p + 1) / 2) n := by
  rw [Nat.centralBinom_eq_two_mul_choose, not_dvd_centralBinom_iff hp n]
  unfold DigitsBelow
  constructor
  · intro h d hd
    have := h d hd
    omega
  · intro h d hd
    have h1 := h d hd
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2 : p = 2 := by
        rcases (Nat.dvd_prime hp).mp (⟨k, by omega⟩ : 2 ∣ p) with e | e
        · omega
        · exact e.symm
      omega
    · omega

/-! ## Counting: the reading is the rank

On numbers whose digits are all below `N`, `expand B N` lists them in increasing order, and the reading of
such a number is the count of such numbers below it. -/

/-- `expand B N` is strictly increasing. -/
theorem expand_strictMono {B N : ℕ} (hN : 1 < N) (hNB : N ≤ B) : StrictMono (expand B N) := by
  intro k l hkl
  rcases Nat.lt_trichotomy (expand B N k) (expand B N l) with h | h | h
  · exact h
  · have h1 := reinterpret_expand hN hNB k
    have h2 := reinterpret_expand hN hNB l
    rw [h] at h1
    omega
  · have h3 := reinterpret_lt_of_lt (B := B) (N := N) (by omega) (by omega) (expand B N k) (expand B N l)
      (digitsBelow_expand hN hNB l) (digitsBelow_expand hN hNB k) h
    rw [reinterpret_expand hN hNB k, reinterpret_expand hN hNB l] at h3
    omega

/-- There are infinitely many numbers whose base `B` digits are all below `N`. -/
theorem infinite_digitsBelow {B N : ℕ} (hN : 1 < N) (hNB : N ≤ B) :
    (Set.ofPred (DigitsBelow B N)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨expand B N (a + 1), digitsBelow_expand hN hNB (a + 1), ?_⟩
  have h1 := reinterpret_expand hN hNB (a + 1)
  have h2 := reinterpret_le hNB (expand B N (a + 1))
  omega

/-- `expand B N k` is the `k`-th number (counting from 0) whose base `B` digits are all below `N`. -/
theorem expand_eq_nth {B N : ℕ} (hN : 1 < N) (hNB : N ≤ B) (k : ℕ) :
    expand B N k = Nat.nth (DigitsBelow B N) k := by
  have hinf := infinite_digitsBelow hN hNB
  have hmem : ∀ n : ℕ, n ∈ {n : ℕ | ∀ hf : (Set.ofPred (DigitsBelow B N)).Finite, n < hf.toFinset.card} :=
    fun n hf => absurd hf hinf
  exact Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (expand B N)
    (fun y hy => ⟨reinterpret B N y, hmem _, expand_reinterpret hN hNB hy⟩)
    (fun x _ => digitsBelow_expand hN hNB x)
    ((expand_strictMono hN hNB).strictMonoOn _) (hmem k)

/-- The counting statement: for a number `n` whose base `B` digits are all below `N`, the reading of `n` in
base `N` is the number of such numbers below `n`. -/
theorem reinterpret_eq_count {B N : ℕ} (hN : 1 < N) (hNB : N ≤ B) [DecidablePred (DigitsBelow B N)]
    {n : ℕ} (hn : DigitsBelow B N n) : reinterpret B N n = Nat.count (DigitsBelow B N) n := by
  have h1 := expand_reinterpret hN hNB hn
  have h2 := expand_eq_nth hN hNB (reinterpret B N n)
  have h3 := Nat.count_nth_of_infinite (infinite_digitsBelow hN hNB) (reinterpret B N n)
  rw [← h2, h1] at h3
  exact h3.symm

end BaseNJumper
