# P1 backfill for han-2612-stern-lean

**Local verification passed on 30 December 2026.** The checkout started at `2330e8e8b61a6faf00d223041281b0023f598717`, matching the audit. The six original checksums matched before editing. The changes are local. Nothing was pushed.

## Acceptance run

```sh
python3 -I -B ci/verify.py
```

The command exited 0 on macOS arm64 with Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`), Python 3.14.8 and Apple Clang 21.0.0 via `g++`. The strict SHA-256 check covered all 13 files other than the manifest itself before and after execution.

| Check | Observed result |
|---|---|
| Lean with `-DautoImplicit=false -DwarningAsError=true` | 24 original theorem types matched separate declarations. All 220 compiled theorem records, including generated helpers, matched the exact transitive axiom sets in [ci/contract.json](ci/contract.json). |
| Inventory by module | 95 in Han2612Stern, 87 in Han2612Border, 38 in ci.Spec |
| C++17 with `-O2 -Wall -Wextra -Werror` | 800 shift/size pairs, 2,400 residues. All three primes evaluated at every order. |
| Exact candidate checks | H₁(4) = 0 over 24 terms and H₂(7) = 0 over 5,040 terms. No other zero through order 400. |
| Independent Python integer elimination | H₀ at 1..120, H₁ and H₂ at 1..400. All 2,400 reductions matched C++. |
| Shared input and coefficients | 801 Stern entries, 231 divided differences and 116 border entries matched the compiled Lean definitions. |
| Matrix reductions | 117 pairs at 3..119. Both determinants odd in 59 cases and even in 58. |
| Additional finite checks | 231 quadratic coefficients, 60 Hankel bits, 118 Desnanot–Jacobi identities, 51 odd-prime residues, and the zero lists and valuations in [FINDINGS.md](FINDINGS.md). |

Both companions returned status 0 with empty stderr and rejected extra arguments with status 2. The gate also rejected an extra argument.

| Companion | Stdout lines | Bytes | SHA-256 of stdout |
|---|---:|---:|---|
| `scan_h1.cpp` | 805 | 36,830 | `59e3eccac00cde79d6182cc69adf5e7780728c376c914c4cbcab94b3a13bb603` |
| `check_hankel.py` | 410 | 92,246 | `a87d4d490be0b06e1fc5c25ad6d6d8ff1ac76c71c65412d690df67f65216fcf7` |

## Corrections and failure checks

The original scan accepted arbitrary candidate lists and filled unevaluated residues with 1. The replacement reuses leading minors across sizes, validates the lists and expands the two candidates over the integers. A separate per-size elimination matched all residues. A build with undefined-behavior sanitization produced identical output.

The Python verification was absent. The new companion constructs the reduced matrices and checks the finite statements directly. The documentation separates the two parity classes and removes the inference of unbounded valuation growth from finite data.

The Lean changes replace five deprecated rewrites, remove the 32-bit multiplier cutoff and check the side conditions on all eight Han substitutions. The two Stern sequences and the numerator of the divided difference now agree by proof for every index. The eight-step result checks polynomial triples. The general determinant conjecture for every n ≥ 5 remains open here.

During development, temporary copies failed as intended for a missing file, an unlisted source, a stale checksum, a shortened Lean coefficient range, a changed axiom set and a truncated Python output row. C++ also rejected a shortened scan and a mismatched candidate list.

## CI boundary

The [workflow](.github/workflows/lean-and-companion-ci.yml) targets `self-hosted` with read-only contents and checkout credential persistence disabled. Its YAML parsed and the shell steps passed syntax checks. Running the setup step locally found Lean 4.37.1 on PATH and skipped apt-get. The Linux installation branch and GitHub Actions were not exercised. No runner registration or external fork-approval settings changed.
