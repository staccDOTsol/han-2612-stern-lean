# Shifted Stern Hankel Determinants: Findings (`arXiv:2612.26228`, `FC#12775`)

Let `s(n)` be Stern's diatomic sequence (`s(0) = 0, s(1) = 1, s(2n) = s(n), s(2n+1) = s(n) + s(n+1)`), and let

```
H_k(n) = det(s(i + j + k))_{0 <= i, j <= n - 1}.
```

## 1. Proved and Formalized in Lean 4.37.1 (`staccDOTsol/han-2612-stern-lean`, `a2eabd3`)

- `Han2612Stern.lean` (`394L`, zero Mathlib, zero `Std`, std-3 axioms):
  - `gSeq_func_eq`: `G(x) = (1 + x + x^2) * G(x^2)` in `Z[[x]]` for `G(x) = S(x)/x`.
  - `hSeq_func_eq`: `(1 + x^3)^2 * H(x) = (1 + x + x^2) * H(x^2)` in `Z[[x]]` for `H(x) = (1 - x^3)^2 * G(x)`.
  - `han_period8_exact`: exact 8-step purely periodic Han (2016) super C-fraction `f_8(x) = D(x)` in `F_2(x)` for the root `D(x)` of `x^6 * D^2 + (1 + x + x^3 + x^4) * D + (1 + x + x^2 + x^3 + x^4) = 0`, with pure `x`-power cancellations `fac = x^2` (steps `0..6`) and `fac = x^10` (step `7`).
  - `hSeq_even_0_39`, `dSeq_quad_0_39`: exact checks for `k < 40`.
- `Han2612Border.lean` (`249L`, zero Mathlib, zero `Std`, 0 errors / 0 warnings, std-3 axioms):
  - `stern_mod2_eq`: `stern k % 2 = if k % 3 = 0 then 0 else 1` (all `k`).
  - `stern_mod2_periodic`: `stern (k + 3) % 2 = stern k % 2` (all `k`).
  - `row_diff_even`: `2 | (stern (k + 3) - stern k)` (all `k`).
  - `row2_even`: `2 | (stern (j + 3) - stern (j + 2) - stern (j + 1))` (all `j`).
  - `border_diff_exact`, `border_diff_mod2`, `border_prefix_mod2`: exact proof that the border row `b0` of `B(n)` satisfies `b0Int (j+1) - b0Int j = dInt j (mod 2)` and `b0Int j = 1 + sum_{k<j} dInt k (mod 2)` for all `j`.

## 2. Numerical Structure for `n in {2, 3} (mod 4)` vs `n in {0, 1} (mod 4)`

- **`n in {2, 3} (mod 4)`**: For all `n = 3..119` (`117/117`, zero exceptions), `det(M(n)) = 1 (mod 2)`, i.e. **`v_2(H_1(n)) = n - 2` exactly** (hence `H_1(n) != 0`).
- **`n in {0, 1} (mod 4)`**: **`v_2(H_1(n)) - (n - 2)` is unbounded** in `[1, 65]`:
  - `n = 4`: `H_1(4) = 0` (`v_2 = inf`)
  - `n = 16`: `v_2(H_1(16)) = 20 = (n - 2) + 6`
  - `n = 49`: `v_2(H_1(49)) = 54 = (n - 2) + 7`
  - `n = 61`: `v_2(H_1(61)) = 67 = (n - 2) + 8`
  Thus **no fixed mod-`2^k` congruence** can rule out zeros for `n in {0, 1} (mod 4)` (unlike `H_0(n)`, where `v_2(H_0(n)) - (n - 2)` is identically `0` for `n = 0, 2, 3 mod 4` and `1` for `n = 1 mod 4`).
- **Desnanot-Jacobi identity** (verified exact for `n = 2..11`):
  ```
  H_0(n + 1) * H_2(n - 1) = H_0(n) * H_2(n) - H_1(n)^2 .
  ```
  At `n = 8, 9, 20, 21, 24, 25, 32, 33`, the two terms on the left and right have strictly different 2-adic valuations (e.g., `H_2(7) = 0` at `n = 8`), forcing `H_1(n) != 0` and `v_2(H_1(n)) = n - 1`. At `n = 4, 5, 12, 13, 16, 17, 28, 29`, the 2-adic valuations tie, allowing cancellations (`H_1(4) = 0`, `v_2(H_1(16)) = 20`).
- **Odd primes**: For `n in {0, 1} (mod 4)` in `[1, 34]`: `H_1(n) mod 3` vanishes at `[4, 32]`; `mod 5` at `[4, 12, 17, 21, 24, 28]`; `mod 7` at `[4, 20, 28]`.
- **C++17 3-prime CRT scan (`n = 1..400`, primes `1000000007, 1000000009, 998244353`)**:
  - `H_1(n)` zeros in `[1, 400]`: **only `n = 4`** (no counterexample in `[5, 400]`).
  - `H_2(n)` zeros in `[1, 400]`: **only `n = 7`**.
- **Exact `v_2(H_1(n)) - (n - 2)` records in `[1, 100]`** (`n = 4` excluded):
  - `n = 1 (mod 4 = 1): v_2 = 0, diff = 1`
  - `n = 5 (mod 4 = 1): v_2 = 5, diff = 2`
  - `n = 13 (mod 4 = 1): v_2 = 14, diff = 3`
  - `n = 16 (mod 4 = 0): v_2 = 20, diff = 6`
  - `n = 49 (mod 4 = 1): v_2 = 54, diff = 7`
  - `n = 61 (mod 4 = 1): v_2 = 67, diff = 8` (still max in `[1, 100]`, consistent with slow logarithmic growth)

## 3. Open Gap

- Completing `FC#12775` (`H_1(n) != 0` for all `n >= 5`) requires:
  1. Closing `det(B(n)) = 1 (mod 2)` for all `n in {2, 3} (mod 4)` inside Lean using `Han2612Stern` + `Han2612Border` (the border `b0[j] = 1 + sum_{k<j} d[k]`).
  2. Finding a non-2-adic (or higher-order / multi-prime / real-analytic) invariant ruling out `H_1(n) = 0` for `n in {0, 1} (mod 4)` when `v_2(H_0(n+1) H_2(n-1)) = v_2(H_0(n) H_2(n))`.
