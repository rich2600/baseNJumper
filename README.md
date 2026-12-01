# base9

Reading a decimal numeral as a base 9 numeral, with machine-checked lemmas in Lean 4.

**What this is:** a small, proved library about one map on natural numbers.
**What this is not:** a result about any open problem. It is a reference for later work.

## The map

Take the decimal digits of `n` and read them in base 9.

```
371  ->  3 * 81 + 7 * 9 + 1  =  243 + 63 + 1  =  307
```

In Lean: `Base9.reinterpret n = Nat.ofDigits 9 (Nat.digits 10 n)`.

If `n` has no digit 9, its digits are a genuine base 9 numeral, and the map is then one-to-one.

## The base 9 lemma

For every natural number `n ≥ 10` with at most `k + 1` digits:

1. the base 9 reading is strictly smaller than `n`;
2. it loses **at least a tenth**: `reinterpret n + n / 10 ≤ n` (with `n / 10` rounded down);
3. it keeps **at least `(9/10)^k`**: `9^k * n ≤ 10^k * reinterpret n`.

```lean
theorem Base9.base9_lemma (k n : ℕ) (h10 : 10 ≤ n) (hk : n < 10 ^ (k + 1)) :
    reinterpret n < n ∧ reinterpret n + n / 10 ≤ n ∧ 9 ^ k * n ≤ 10 ^ k * reinterpret n
```

So "removes about 10 percent" is the **minimum**. The loss grows with the number of digits:

| digits | loss is at least | loss is at most |
|---|---|---|
| 2 | about 9.1% | 10% |
| 3 | about 10% | 19% |
| 4 | about 10% | 27.1% |
| 5 | about 10% | 34.39% |
| d | `n / 10` rounded down | `1 - (9/10)^(d-1)` |

The example `371 -> 307` loses 64, which is 17.3%.

The lemma holds for every `n`, with or without a digit 9. The digit 9 matters for the next part.

## Numbers with no digit 9

| statement | Lean name |
|---|---|
| strictly increasing on numbers with no digit 9 | `reinterpret_lt_of_lt` |
| one-to-one on numbers with no digit 9 | `reinterpret_injective` |
| every natural number is hit: `reinterpret (expand k) = k` | `reinterpret_expand` |
| `expand k` has no digit 9 | `nineFree_expand` |
| `expand (reinterpret n) = n` when `n` has no digit 9 | `expand_reinterpret` |
| with a 9 allowed it is not one-to-one: 19 and 20 both give 18 | `collision_19_20` |

`expand k` writes `k` in base 9 and reads the digits in base 10. Together these say: the base 9 reading is an
order-preserving bijection from the numbers with no digit 9 onto all natural numbers.

A consequence, stated here in words and **not yet formalised**: for `n` with no digit 9, `reinterpret n` is the
number of natural numbers below `n` that have no digit 9.

## All lemmas

| Lean name | statement |
|---|---|
| `reinterpret_digit` | `reinterpret (10 * q + r) = r + 9 * reinterpret q` for `r < 10` |
| `example_371` | `reinterpret 371 = 307` |
| `reinterpret_le` | `reinterpret n ≤ n` |
| `tenth_drop` | `reinterpret n + n / 10 ≤ n` |
| `reinterpret_lt` | `10 ≤ n → reinterpret n < n` |
| `reinterpret_of_lt_ten` | `n < 10 → reinterpret n = n` |
| `pow_bound` | `n < 10 ^ (k + 1) → 9 ^ k * n ≤ 10 ^ k * reinterpret n` |
| `nineFree_digit` | `NineFree (10 * q + r) ↔ r ≠ 9 ∧ NineFree q` for `r < 10` |
| `reinterpret_lt_of_lt` | `NineFree m → NineFree n → m < n → reinterpret m < reinterpret n` |
| `reinterpret_injective` | injective on `NineFree` |
| `digits_expand` | `Nat.digits 10 (expand k) = Nat.digits 9 k` |
| `nineFree_expand`, `reinterpret_expand`, `expand_reinterpret` | the inverse |
| `collision_19_20` | `reinterpret 19 = reinterpret 20` |
| `base9_lemma` | the three-part statement above |

## How it was checked

- File: [`Base9.lean`](Base9.lean), one file, `import Mathlib` only.
- Compiled with Lean `v4.33.1` against Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`
  (the revision pinned by google-deepmind/formal-conjectures at commit `9097e2f90e66`, which lefttosolve.com uses).
- No `sorry`. Axioms reported by `#print axioms` for `base9_lemma`, `expand_reinterpret`, `example_371`,
  `collision_19_20`: `propext`, `Classical.choice`, `Quot.sound` only.
- Limit: the file was compiled on its own inside that pinned environment. `lake build` from a fresh clone of this
  repository has not been run.

To build:

```
lake exe cache get
lake build
```

## Using it in a lefttosolve.com proof

Proof files there may import only the given statement module and Mathlib, so this repository cannot be imported.
Copy the definitions and the lemmas you need into your proof file, inside a namespace. `Base9.lean` contains no
string literals, no `#` commands and no notation, so it can be pasted as is (drop the `import Mathlib` line if the
proof file already has its imports, and keep the licence notice).

## Licence

Apache License 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
