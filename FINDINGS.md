# Shifted Stern Hankel determinants

For Stern’s diatomic sequence s, write H_r(n) = det(s(i+j+r)) with 0 ≤ i,j < n. The [Lean results](README.md#what-lean-proves) concern coefficients, polynomial substitutions, row divisibility and border identities. The determinant ranges below are computational.

## Zeros through order 400

| Shift r | Orders tested | All three residues zero | Integer expansion | Other orders with a nonzero residue |
|---|---|---|---|---|
| 1 | 1..400 | 4 | H₁(4) = 0 over 24 permutations | 399 |
| 2 | 1..400 | 7 | H₂(7) = 0 over 5,040 permutations | 399 |

[The C++ scan](scan_h1.cpp) computes every leading minor for each shift modulo each of 1000000007, 1000000009 and 998244353. A nonzero residue at any prime suffices to prove nonvanishing. When all three vanish, the integer could still be a nonzero multiple of their product. The scan rejects any unexpected list before expanding the two candidates exactly.

One elimination of the order-400 matrix gives all 400 residues for a shift and prime. Fix a prefix of n rows. If each of the first n pivots lies within the prefix, the signed product of those pivots gives its leading determinant. Otherwise consider the first swap crossing the boundary. Because the search takes the first available nonzero pivot, the entire remaining portion of that column inside the prefix is zero. The leading square is singular. The algorithm continues with the larger matrix and fails if it runs out of pivots there.

Python computes H₁ and H₂ over the integers independently for all 400 sizes. The gate reduces each result modulo each prime and compares all 2,400 values with the C++ output.

## What the 117 parity comparisons cover

For the H₁ matrix with original rows Rᵢ, form M using R₀, R₁, (R₂−R₁−R₀)/2 and then (Rᵢ−Rᵢ₋₃)/2 for i ≥ 3. These operations give H₁(n) = 2^(n−2) det M. The same column subtractions without division leave a top-left block invertible mod 2 and a top-right block zero mod 2. Call the lower-right (n−2) × (n−2) block B.

[The Python verifier](check_hankel.py) constructs both matrices for every n = 3..119, checks the block entries over the integers, and computes both determinants over F₂. It compares each with the parity of the exact quotient H₁(n)/2^(n−2).

| n mod 4 | Count | det M mod 2 = det B mod 2 | Consequence |
|---|---|---|---|
| 2, 3 | 59 | 1 | v₂(H₁(n)) = n−2 |
| 0, 1 | 58 | 0 | 2^(n−1) divides H₁(n), including the zero at n = 4 |

With zero-based indices, the integer entries are given by

```text
r₂(j) = (s(j+3) − s(j+2) − s(j+1))/2
b₀(j) = r₂(j+3) − r₂(j)
d(j)  = (s(j+7) − 2s(j+4) + s(j+1))/2
B     = [ r₂(2)−r₂(1)−r₂(0)       b₀ᵀ       ]
        [ b₀                     (d(i+j))  ]
```

The last block has order n−3. Lean proves for every j that

```text
b₀(j+1) − b₀(j) = d(j) + (s(j+4) − s(j+1)) − (s(j+6) − s(j+3))
b₀(j+1) − b₀(j) ≡ d(j)             (mod 2)
b₀(j)           ≡ 1 + Σ_{k<j} d(k)  (mod 2).
```

Python checks the border prefix for j = 0..115 and the quadratic for k = 0..230. The 60 determinants det(d(i+j)) mod 2 of orders m = 1..60 give five repetitions of `111111100001`, starting at m = 1. The zero positions have m mod 12 in {8, 9, 10, 11} in this range.

## Exact valuations and small primes

The Python computation uses fraction-free Bareiss elimination with exact division checks. It records a zero leading minor before exchanging adjacent rows to proceed. All larger leading squares contain both rows. If the adjacent pivot is insufficient, verification fails.

For H₀, order 1 gives zero. At every n = 2..120, v₂(H₀(n)) equals n−2 plus one when n ≡ 1 mod 4, and equals n−2 otherwise.

At n = 4, v₂(H₁(n)) is infinite. Among the other 99 orders in 1..100 the successive records are

| n | 1 | 5 | 13 | 16 | 49 | 61 |
|---|---|---|---|---|---|---|
| v₂(H₁(n)) | 0 | 5 | 14 | 20 | 54 | 67 |
| Excess over n−2 | 1 | 2 | 3 | 6 | 7 | 8 |

The largest finite excess observed through order 100 is 8. This leaves its long-term growth unresolved.

For every n = 2..119 the verifier checks the Desnanot–Jacobi identity

```text
H₀(n+1) H₂(n−1) = H₀(n) H₂(n) − H₁(n)².
```

Restricting to n = 4..33 with n ≡ 0 or 1 mod 4, the two products have unequal 2-adic valuations at 8, 9, 20, 21, 24, 25, 32 and 33. Each has v₂(H₁(n)) = n−1. The product valuations tie at 4, 5, 12, 13, 16, 17, 28 and 29, where cancellation is possible.

For the 17 orders in 1..34 with n ≡ 0 or 1 mod 4, the 51 residue checks give these complete lists.

| Prime | Orders where H₁ vanishes modulo the prime |
|---|---|
| 3 | 4, 32 |
| 5 | 4, 12, 17, 21, 24, 28 |
| 7 | 4, 20, 28 |

## Open question

The finite scans leave H₁(n) ≠ 0 for all n ≥ 5 unproved. A proof along this route would need to extend the bordered determinant parity result to all n ≡ 2 or 3 mod 4 and handle the even reduced determinants in the other two residue classes.
