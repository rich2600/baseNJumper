# baseNJumper

Reading a numeral written in one base as a numeral in a smaller base, with machine-checked lemmas in Lean 4.

**What this is:** a small, proved library about one family of maps on natural numbers.
**What this is not:** a result about any open problem. It is a reference for later work.

This repository replaces the earlier `base9` repository. Base 9 is now one case (`B = 10`, `N = 9`).

## The map

Write `n` in base `B`. Read the same digits in a smaller base `N`.

```
371 (base ten) read in base 9:   3 * 81 + 7 * 9 + 1  =  307
371 (base ten) read in base 8:   3 * 64 + 7 * 8 + 1  =  249
```

In Lean: `BaseNJumper.reinterpret B N n = Nat.ofDigits N (Nat.digits B n)`.

If every digit of `n` is below `N`, the digits are a genuine base `N` numeral, and the map is then one-to-one.

## The jumper

`jump B n` reads `n` in the **smallest** base its digits allow: largest digit plus one.

| n (base ten) | largest digit | jumps to base | value | kept |
|---|---|---|---|---|
| 371 | 7 | 8 | 249 | 67.1% |
| 1234 | 4 | 5 | 194 | 15.7% |
| 1010 | 1 | 2 | 10 | 1.0% |
| 9 | 9 | 10 | 9 | 100% |

Proved: the jumper's value is the smallest of all permitted readings (`jump_le`), and never exceeds `n`
(`jump_le_self`). The smaller the digits, the further the number falls.

## The general lemma

For bases `N < B`, and every `n ≥ B` with at most `k + 1` digits in base `B`:

1. the base `N` reading is strictly smaller than `n`;
2. it loses at least `(B - N) * (n / B)`, with `n / B` rounded down;
3. it keeps at least `(N / B)^k`: `N^k * n ≤ B^k * reinterpret B N n`.

```lean
theorem BaseNJumper.baseN_lemma {B N : ℕ} (hB : 1 < B) (hNB : N < B) (k n : ℕ)
    (hn : B ≤ n) (hk : n < B ^ (k + 1)) :
    reinterpret B N n < n ∧ reinterpret B N n + (B - N) * (n / B) ≤ n ∧
      N ^ k * n ≤ B ^ k * reinterpret B N n
```

For decimal numbers this reads:

| read in base | loses at least | keeps at least (d digits) |
|---|---|---|
| 9 | 10% | `0.9^(d-1)` |
| 8 | 20% | `0.8^(d-1)` |
| 7 | 30% | `0.7^(d-1)` |
| 6 | 40% | `0.6^(d-1)` |
| 5 | 50% | `0.5^(d-1)` |
| 4 | 60% | `0.4^(d-1)` |
| 3 | 70% | `0.3^(d-1)` |
| 2 | 80% | `0.2^(d-1)` |

("Loses at least" is `(10 - N) * (n / 10)` with the division rounded down, so it is slightly under the stated
percentage for small `n`.)

The lemma holds for every `n`, whether or not its digits are below `N`. The digit condition matters for the next part.

## Numbers whose digits are all below N

| statement | Lean name |
|---|---|
| strictly increasing on such numbers | `reinterpret_lt_of_lt` |
| one-to-one on such numbers | `reinterpret_injective` |
| every natural number is hit: `reinterpret B N (expand B N k) = k` | `reinterpret_expand` |
| `expand B N k` has all digits below `N` | `digitsBelow_expand` |
| `expand B N (reinterpret B N n) = n` on such numbers | `expand_reinterpret` |

`expand B N k` writes `k` in base `N` and reads the digits in base `B`. Together: the reading is an
order-preserving bijection from the numbers whose base `B` digits are all below `N` onto all natural numbers.

Examples of the sets this describes:

- `B = 10, N = 9`: decimal numbers with no digit 9;
- `B = 3, N = 2`: numbers with only the digits 0 and 1 in base 3 (sums of distinct powers of 3);
- `B = p, N = (p + 1) / 2`: numbers `n` for which the prime `p` does not divide `C(2n, n)` (proved below as
  `not_dvd_centralBinom_iff_digitsBelow`).

**The reading is the rank** (proved): for `n` with all digits below `N`, `reinterpret B N n` is the number of
such numbers below `n` (`reinterpret_eq_count`), and `expand B N k` is the `k`-th such number counting from 0
(`expand_eq_nth`).

## All lemmas

| Lean name | statement |
|---|---|
| `reinterpret_digit` | `reinterpret B N (B * q + r) = r + N * reinterpret B N q` for `r < B` |
| `reinterpret_le` | `N ≤ B → reinterpret B N n ≤ n` |
| `reinterpret_mono_base` | `N ≤ M → reinterpret B N n ≤ reinterpret B M n` |
| `drop` | `reinterpret B N n + (B - N) * (n / B) ≤ n` |
| `reinterpret_lt` | `N < B → B ≤ n → reinterpret B N n < n` |
| `reinterpret_of_lt` | `n < B → reinterpret B N n = n` |
| `pow_bound` | `n < B ^ (k + 1) → N ^ k * n ≤ B ^ k * reinterpret B N n` |
| `digitsBelow_digit` | `DigitsBelow B N (B * q + r) ↔ r < N ∧ DigitsBelow B N q` |
| `reinterpret_lt_of_lt`, `reinterpret_injective` | strictly increasing and injective on `DigitsBelow` |
| `digits_expand`, `digitsBelow_expand`, `reinterpret_expand`, `expand_reinterpret` | the inverse |
| `digitsBelow_iff_minBase_le`, `digitsBelow_minBase` | `minBase` is the smallest permitted base |
| `jump_le`, `jump_le_self` | the jumper is the smallest permitted reading, and at most `n` |
| `expand_strictMono`, `infinite_digitsBelow`, `expand_eq_nth`, `reinterpret_eq_count` | the reading is the rank |
| `example_371_base9`, `example_371_base8` | `307` and `249` |
| `baseN_lemma`, `base9_lemma` | the three-part statement, general and for decimal base 9 |

## Extensions

**Any set of allowed digits.** `DigitsIn B S n` says every base `B` digit of `n` lies in `S`;
`reinterpretWith f B N n` relabels each digit by `f` and reads the result in base `N`.

| Lean name | statement |
|---|---|
| `reinterpretWith_lt_of_lt` | strictly increasing on numbers with digits in `S`, when `f` is strictly increasing on `S`, positive on nonzero allowed digits, and spreads over less than `N` |
| `reinterpretWith_injective` | hence one-to-one there |
| `cantor_lt_of_lt` | example: digits 0 and 2 in base 3, halved and read in base 2 |
| `zeroless_decimal_lt_of_lt` | example: decimal numbers with no digit 0, read in base 9 |

Not proved for this general form: that every natural number is hit (the inverse map).

**The no-carry criterion (Kummer, via the theorem of Lucas).**

```lean
theorem BaseNJumper.not_dvd_centralBinom_iff_digitsBelow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ p ∣ n.centralBinom ↔ DigitsBelow p ((p + 1) / 2) n
```

A prime `p` does not divide `C(2n, n)` exactly when every base `p` digit of `n` is below `(p + 1) / 2`.
So `C(2n, n)` is coprime to 105 exactly when `n` has base 3 digits below 2, base 5 digits below 3 and base 7
digits below 4 (the setting of an open problem of Graham; that combination is not proved to occur infinitely often).

## First application: OEIS A190640

[`A190640.lean`](A190640.lean) proves a conjecture recorded in the OEIS since 2016.

A190640 lists the numbers whose base 3 expansion ends in 2 and contains no 1 (2, 8, 20, 26, 56, ...).
The entry conjectures `a(n) = A055246(n) + 1`. Proved here:

```lean
theorem BaseNJumper.A190640.a190640 (n : ℕ) : Nat.nth P n = Nat.nth Q n + 1
```

with `P k := k % 3 = 2 ∧ 1 ∉ Nat.digits 3 k` and `Q x := ∃ c, 2 ∉ Nat.digits 3 c ∧ x = 6 * c + 1`.

- What it is: a proof that the two digit-defined lists differ by exactly 1, term by term.
- What it is not: a deep result. The key step is that a number with no digit 1 in base 3 is twice a number with no
  digit 2.
- Limit: A055246 is taken through the formula in its own OEIS entry (`1 + 6 * A005836`), not through its original
  definition by the intervals removed in the Cantor set construction. That equivalence is not formalised here.
- Checked the same way as the library (compiled together with `BaseNJumper.lean`, standard axioms only).

## How it was checked

- File: [`BaseNJumper.lean`](BaseNJumper.lean), one file, `import Mathlib` only.
- Compiled with Lean `v4.33.1` against Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`
  (the revision pinned by google-deepmind/formal-conjectures at commit `9097e2f90e66`, which lefttosolve.com uses).
- No `sorry`. Axioms reported by `#print axioms` for `baseN_lemma`, `base9_lemma`, `expand_reinterpret`, `jump_le`,
  `jump_le_self` and both examples: `propext`, `Classical.choice`, `Quot.sound` only.
- The rows for 1234, 1010 and 9 in the jumper table are plain arithmetic; only the 371 rows are Lean theorems.
- Limit: the file was compiled on its own inside that pinned environment. `lake build` from a fresh clone of this
  repository has not been run.

To build:

```
lake exe cache get
lake build
```

## Using it in a lefttosolve.com proof

Proof files there may import only the given statement module and Mathlib, so this repository cannot be imported.
Copy the definitions and the lemmas you need into your proof file, inside a namespace. `BaseNJumper.lean` contains
no string literals, no `#` commands and no notation, so it can be pasted as is (drop the `import Mathlib` line if
the proof file already has its imports, and keep the licence notice).

## Licence

Apache License 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
