> Support independent math & formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# han-2612-stern-lean

**The only zero of H₁(n) for 1 ≤ n ≤ 400 is at n = 4.** The only zero of H₂ in that range is at n = 7. These are finite computational results. The conjecture H₁(n) ≠ 0 for every n ≥ 5 remains open in this repository.

The project studies the shifted Stern Hankel determinants from Guo-Niu Han’s *Nonvanishing of the Hankel determinants of Stern’s diatomic sequence* (`arXiv:2612.26228`, `formal-conjectures#12775`). Author of this repository — Jarett Dunn (`@staccoverflow`).

```text
s(0) = 0,  s(1) = 1,  s(2k) = s(k),  s(2k+1) = s(k) + s(k+1)
H_r(n) = det(s(i+j+r)) for 0 ≤ i,j < n
```

## Reproduce the results

Use Lean 4.37.1, Python 3 with its standard library, a C++17 compiler available as `g++`, and `sha256sum`. Run from the checkout root with no extra files.

```sh
python3 -I -B ci/verify.py
```

The gate checks [SHA256SUMS.txt](SHA256SUMS.txt) with `--strict` before and after execution. It builds all Lean modules in a temporary directory with `-DautoImplicit=false -DwarningAsError=true`, compares every compiled theorem and its exact transitive axiom set with [the contract](ci/contract.json), and checks the 24 original theorem types against [separate declarations](ci/Spec.lean). The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Both companions run without arguments. CI builds C++ with `-std=c++17 -O2 -Wall -Wextra -Werror` and runs Python with `-I -B`. It checks argument rejection, exit status, empty stderr, line counts, exact summaries and full stdout hashes. It compares the values of s(0)..s(800) from both companions with the two Lean implementations, the Python divided differences and border entries with Lean, and all 2,400 modular residues with exact integer determinants.

## What Lean proves

The two original modules use core Lean with no explicit imports.

| Module | Theorem | Scope |
|---|---|---|
| [Han2612Stern](Han2612Stern.lean) | `gSeq_func_eq`, `hSeq_func_eq` | Both functional equations below, coefficient by coefficient for every natural k |
| Han2612Stern | `han_period8_exact` | Eight explicit bitmask substitutions returning to the starting quadratic triple |
| Han2612Stern | `hSeq_even_0_39`, `dSeq_quad_0_39` | Exact divisibility and quadratic coefficient checks for k = 0..39 |
| [Han2612Border](Han2612Border.lean) | `stern_mod2_eq`, `stern_mod2_periodic` | s(k) is even exactly when 3 divides k, with parity of period 3 |
| Han2612Border | `row_diff_even`, `row2_even`, `d_num_even` | Divisibility by two for the row and coefficient numerators at every index |
| Han2612Border | `border_diff_exact`, `border_diff_mod2`, `border_prefix_mod2` | The integer and mod-2 border identities in [FINDINGS.md](FINDINGS.md) for every j |
| [ci/Spec](ci/Spec.lean) | `same_stern`, `same_numerator` | The two Stern implementations agree for all n and `hSeq (k+6) = 2 * dInt k` for every k |

Write G(x) = Σ s(k+1)xᵏ and H(x) = (1−x³)²G(x). The coefficient identities over the integers are

```text
G(x)            = (1 + x + x²) G(x²)
(1 + x³)² H(x)  = (1 + x + x²) H(x²).
```

For d(k) = (s(k+7) − 2s(k+4) + s(k+1))/2, let D have coefficients d(k) mod 2. The quadratic checked through degree 39 in Lean is

```text
x⁶ D² + (1 + x + x³ + x⁴) D + (1 + x + x² + x³ + x⁴) = 0.
```

The eight-step certificate uses the substitution `f = x^k / (u + x^cut f_next)`. In order, the triples (k, u, cut) are

```text
(0, 1, 2)  (0, 1+x, 2)  (0, 1+x, 2)  (0, 1, 2)
(0, 1+x, 2)  (0, 1+x, 2)  (0, 1, 2)  (4, 1+x+x³+x⁴, 6).
```

For each quadratic Af² + Bf + C, the check verifies A(0) = 0, B(0) = u(0) = 1, the lowest exponent k in C, deg u < cut and cut = k+2. It then checks the three coefficient equalities after clearing the denominator. The factors are x² for steps 0..6 and x¹⁰ for step 7. The computation uses XOR and shifts on natural-number masks. Establishing the quadratic for all Stern-derived coefficients, interpreting the cycle as an infinite continued fraction, and deriving an infinite determinant pattern require further arguments.

## Finite verification

- [scan_h1.cpp](scan_h1.cpp) computes **all 2,400 residues** for shifts 1 and 2, sizes 1..400 and primes 1000000007, 1000000009 and 998244353. It reuses one elimination per shift and prime. A single nonzero residue proves nonvanishing. Three zero residues establish divisibility by the prime product. The program requires exactly the two listed candidates and checks their determinants by signed integer permutation sums.
- [check_hankel.py](check_hankel.py) computes exact leading minors for H₀ through order 120 and H₁ and H₂ through order 400 by fraction-free elimination. For n = 3..119 it checks **117** pairs of reduced matrices M and B. Both determinants are odd in the **59** cases with n ≡ 2 or 3 mod 4 and even in the other **58**. It also checks 231 quadratic coefficients, 116 border entries and 60 Hankel determinants of D.

[Findings and ranges](FINDINGS.md) give the reduction, valuations, Desnanot–Jacobi checks and small-prime results. [P1_FIX_RESULT.md](P1_FIX_RESULT.md) records the local backfill evidence.
