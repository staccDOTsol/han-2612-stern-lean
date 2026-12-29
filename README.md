> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# han-2612-stern-lean

Standalone Lean 4 (`v4.37.1`, zero Mathlib, zero `Std` import, zero `sorry`, zero `native_decide`, standard 3 axioms only) formalization of structural theorems on the shifted Stern Hankel determinants

```
H_1(n) = det(s(i + j + 1))_{0 <= i, j <= n - 1}
```

from Guo-Niu Han's December 2026 paper *Nonvanishing of the Hankel determinants of Stern's diatomic sequence* (`arXiv:2612.26228`, `formal-conjectures#12775`).

Author: Jarett Dunn (`@staccoverflow`).

## What Is Formalized

### `Han2612Stern.lean` (`394` lines)

1. **`gSeq_func_eq` (all `k : Nat`)**: The exact `Z[[x]]` functional equation `G(x) = (1 + x + x^2) * G(x^2)` for `G(x) = S(x) / x`, where `S(x) = sum_{n >= 0} s(n) x^n` is Stern's diatomic sequence.
2. **`hSeq_func_eq` (all `k : Nat`)**: The exact `Z[[x]]` functional equation `(1 + x^3)^2 * H(x) = (1 + x + x^2) * H(x^2)` for `H(x) = (1 - x^3)^2 * G(x)`.
3. **`han_period8_exact` (kernel `decide`)**: An exact 8-step purely periodic Han (2016) super C-fraction for the root `D(x)` of
   ```
   x^6 * D^2 + (1 + x + x^3 + x^4) * D + (1 + x + x^2 + x^3 + x^4) = 0
   ```
   in `F_2[[x]]`, with steps
   ```
   (k, u, cut) = (0, 1, 2), (0, 1+x, 2), (0, 1+x, 2), (0, 1, 2),
                 (0, 1+x, 2), (0, 1+x, 2), (0, 1, 2), (4, 1+x+x^3+x^4, 6)
   ```
   and pure `x`-power cancellations `fac = x^2` (steps `0..6`) and `fac = x^10` (step `7`), returning identically to `(A0, B0, C0)`.
4. **`hSeq_even_0_39` and `dSeq_quad_0_39` (kernel `decide`)**: Exact coefficient verification that `d(k) = (s(k+7) - 2*s(k+4) + s(k+1)) / 2 mod 2` agrees with the quadratic root for `k < 40`.

### `Han2612Border.lean` (`249` lines)

Unconditional theorems for all `k, j : Nat` (`0` errors, `0` warnings):

1. **`stern_mod2_eq`**: `stern k % 2 = if k % 3 = 0 then 0 else 1`.
2. **`stern_mod2_periodic`**: `stern (k + 3) % 2 = stern k % 2`.
3. **`row_diff_even`**: `2 | (stern (k + 3) - stern k)`.
4. **`row2_even`**: `2 | (stern (j + 3) - stern (j + 2) - stern (j + 1))`.
5. **`border_diff_exact`**: `b0Int (j + 1) - b0Int j = dInt j + (s(j+4) - s(j+1)) - (s(j+6) - s(j+3))`.
6. **`border_diff_mod2`**: `(b0Int (j + 1) - b0Int j) % 2 = dInt j % 2`.
7. **`border_prefix_mod2`**: `b0Int j % 2 = (1 + sumD j) % 2`.

## Scope Notes

- These two files formalize the exact `Z[[x]]` functional equations, the exact mod-2 row/border reduction identities for all `k, j : Nat`, and the exact 8-step periodic Han super C-fraction identity `f_8(x) = D(x)` in `F_2(x)`.
- They do **not** yet formalize the full determinant theorem `H_1(n) != 0` for all `n >= 5` in Lean 4:
  - For `n in {2, 3} (mod 4)`, Python verification confirms `det(M(n)) == 1 (mod 2)` (hence `v_2(H_1(n)) = n - 2` and `H_1(n) != 0`) for all `n = 3..119` (`117/117`, zero exceptions), and Han's super C-fraction theorem gives `H_m(D) mod 2 = (111111100001)^inf` (checked for `m = 1..60`). Connecting the 1-row border `b0` (`b0[j+1] = b0[j] ^ d[j]`) to `det(B(n)) mod 2 = 1` for all `n in {2, 3} (mod 4)` inside Lean remains future work.
  - For `n in {0, 1} (mod 4)`, `det(M(n)) == 0 (mod 2)` (so `v_2(H_1(n)) >= n - 1`), and `n = 4` is the only zero found in `[1, 54]`. A 2-adic lifting argument (analogous to Han's proof for the unshifted Hankel determinant) is still needed for `n in {0, 1} (mod 4)`.
- `Han2612Stern.lean` compiles with 0 errors and a few harmless `if_neg` deprecation warnings on Lean `v4.37.1` (preserved verbatim to match audited SHA-256).

## Verification

```sh
lean -DautoImplicit=false Han2612Stern.lean
lean -DautoImplicit=false Han2612Border.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit:

- `Han2612Stern.lean`: `han_period8_exact` and `dSeq_quad_0_39` use `[propext, Classical.choice]`; `gSeq_func_eq`, `hSeq_func_eq`, and `hSeq_even_0_39` use `[propext, Classical.choice, Quot.sound]`.
- `Han2612Border.lean`: all `7/7` theorems use `[propext, Classical.choice, Quot.sound]`.
