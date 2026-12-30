"""Finite integer and mod-2 checks for the shifted Stern Hankel matrices."""

import sys


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def divide(a, b):
    """Exact division only. divmod also raises on a zero denominator."""
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError(f"inexact division {a} / {b}")
    return q


def stern():
    s = [0, 1]
    for k in range(2, 801):
        i, odd = divmod(k, 2)
        s.append(s[i] + s[i + 1] if odd else s[i])
    require(len(s) == 801, "incomplete Stern sequence")
    return s


def hankel_minors(s, shift, size):
    """Compute every leading determinant by fraction-free Bareiss elimination.

    Before pivoting at k, the diagonal entry is the order k+1 minor up to
    the sign of previous swaps. Record it even when zero. Only swap k with
    k+1, so every larger leading square retains precisely its original rows.
    Fail if this pivot rule is insufficient for the requested matrices.
    """
    a = [s[i + shift:i + shift + size] for i in range(size)]
    sign = previous = 1
    minors = {}
    for k in range(size - 1):
        minors[k + 1] = sign * a[k][k]
        if a[k][k] == 0:
            require(a[k + 1][k] != 0, f"H{shift} lacks adjacent pivot at {k}")
            a[k], a[k + 1] = a[k + 1], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                a[i][j] = divide(pivot * a[i][j] - a[i][k] * a[k][j], previous)
        previous = pivot
    minors[size] = sign * a[-1][-1]
    require(len(minors) == size, f"incomplete H{shift} sweep")
    return minors


def det2(matrix):
    """Over F₂ a square matrix has determinant one iff it has full rank."""
    n = len(matrix)
    require(n and all(len(row) == n for row in matrix), "invalid determinant shape")
    rows = [sum((x % 2) << j for j, x in enumerate(row)) for row in matrix]
    for k in range(n):
        mask = 1 << k
        pivot = next((i for i in range(k, n) if rows[i] & mask), None)
        if pivot is None:
            return 0
        rows[k], rows[pivot] = rows[pivot], rows[k]
        for i in range(k + 1, n):
            if rows[i] & mask:
                rows[i] ^= rows[k]
    return 1


def check_d(s):
    # The largest block B(119) uses dInt through index 2*(119-3)-2.
    d = [divide(s[k + 7] - 2 * s[k + 4] + s[k + 1], 2) for k in range(231)]
    defects = []
    for k in range(len(d)):
        # Frobenius squaring sends coefficient i to 2*i over F₂.
        square = d[(k - 6) // 2] if k >= 6 and k % 2 == 0 else 0
        linear = sum(d[k - i] for i in (0, 1, 3, 4) if i <= k)
        defects.append((square + linear + int(k <= 4)) % 2)
    require(defects == [0] * 231, "quadratic defect or coefficient count mismatch")
    bits = "".join(str(det2([d[i:i + m] for i in range(m)])) for m in range(1, 61))
    require(bits == "111111100001" * 5, f"unexpected H_m(D) bits {bits}")
    return d, bits


def check_borders(s, h1, d):
    r2 = [divide(s[j + 3] - s[j + 2] - s[j + 1], 2) for j in range(119)]
    border = [r2[j + 3] - r2[j] for j in range(116)]
    prefix, prefixes = 1, 0
    for j, b in enumerate(border):
        require(b % 2 == prefix % 2, f"border prefix at {j}")
        prefixes += 1
        prefix += d[j]
    require(prefixes == 116, f"incorrect border prefix count {prefixes}")

    parity = []
    for n in range(3, 120):
        # All row differences use the original H1 matrix. Each row from
        # index 2 onwards contributes exactly one factor of 2 to the scaling.
        rows = [s[i + 1:i + n + 1] for i in range(n)]
        matrix = rows[:2] + [r2[:n]]
        for i in range(3, n):
            matrix.append([divide(rows[i][j] - rows[i - 3][j], 2) for j in range(n)])

        # The same column differences, without division, leave the first
        # two columns intact. The top left 2×2 block is invertible mod 2.
        right = [[row[2] - row[1] - row[0]] +
                 [row[j] - row[j - 3] for j in range(3, n)] for row in matrix]
        require(det2([row[:2] for row in matrix[:2]]) == 1 and
                all(x % 2 == 0 for row in right[:2] for x in row), f"top block at {n}")
        block = right[2:]
        width = n - 3
        expected = [[r2[2] - r2[1] - r2[0]] + border[:width]]
        expected.extend([border[i]] + d[i:i + width] for i in range(width))
        require(block == expected, f"bordered Hankel structure at {n}")
        m_bit, b_bit = det2(matrix), det2(block)
        reduced = divide(h1[n], 1 << (n - 2))
        require(m_bit == b_bit == reduced % 2 == int(n % 4 in (2, 3)),
                f"parity mismatch at {n}")
        parity.append(m_bit)
    counts = (len(parity), parity.count(1), parity.count(0))
    require(counts == (117, 59, 58), f"incorrect M and B counts {counts}")
    return border, counts


def v2(x):
    # None denotes infinite valuation and is never used in finite arithmetic.
    return (x & -x).bit_length() - 1 if x else None


def check_valuations(h0, h1, h2):
    zeros = [[n for n, value in h.items() if value == 0] for h in (h0, h1, h2)]
    require(zeros == [[1], [4], [7]], f"unexpected H0,H1,H2 zeros {zeros}")
    unshifted = [v2(h0[n]) for n in range(2, 121)]
    require(unshifted == [n - 2 + int(n % 4 == 1) for n in range(2, 121)],
            "unexpected H0 valuations")

    records = []
    finite = 0
    for n in range(1, 101):
        val = v2(h1[n])
        if val is None:
            require(n == 4, f"unexpected infinite valuation at {n}")
        else:
            finite += 1
            excess = val - (n - 2)
            if not records or excess > records[-1][2]:
                records.append((n, val, excess))
    require(finite == 99 and records == [(1, 0, 1), (5, 5, 2), (13, 14, 3), (16, 20, 6),
                                        (49, 54, 7), (61, 67, 8)], f"H1 records {records}")

    checked, ties, unequal = 0, [], []
    for n in range(2, 120):
        left = h0[n + 1] * h2[n - 1]
        right = h0[n] * h2[n]
        require(left == right - h1[n] ** 2, f"Desnanot-Jacobi at {n}")
        checked += 1
        if n <= 33 and n % 4 in (0, 1):
            if v2(left) == v2(right):
                ties.append(n)
            else:
                unequal.append(n)
                require(v2(h1[n]) == n - 1, f"unequal-product valuation at {n}")
    require(checked == 118 and ties == [4, 5, 12, 13, 16, 17, 28, 29] and
            unequal == [8, 9, 20, 21, 24, 25, 32, 33], f"DJ cases {checked} {ties} {unequal}")

    orders = [n for n in range(1, 35) if n % 4 in (0, 1)]
    odd = {p: [n for n in orders if h1[n] % p == 0] for p in (3, 5, 7)}
    require(len(orders) == 17 and odd == {3: [4, 32], 5: [4, 12, 17, 21, 24, 28],
                                         7: [4, 20, 28]}, f"odd-prime cases {odd}")
    print(f"zeros H0,H1,H2={zeros} H0 valuations={len(unshifted)}")
    print(f"H1 finite valuations through 100={finite} records(n,v2,excess)={records}")
    print(f"Desnanot-Jacobi={checked} ties={ties} unequal={unequal}")
    print(f"odd-prime residues={len(orders) * len(odd)} zeros={odd}")


def main():
    if len(sys.argv) != 1:
        print("usage: check_hankel.py", file=sys.stderr)
        return 2
    s = stern()
    h0 = hankel_minors(s, 0, 120)
    h1 = hankel_minors(s, 1, 400)
    h2 = hankel_minors(s, 2, 400)
    d, bits = check_d(s)
    border, (count, odd, even) = check_borders(s, h1, d)
    print("stern", *s)
    for n in range(1, 401):
        print("exact", n, h1[n], h2[n])
    print("dInt", *d)
    print("b0Int", *border)
    print(f"minors H0={len(h0)} H1={len(h1)} H2={len(h2)}")
    print(f"quadratic coefficients={len(d)} H_m(D)={len(bits)} bits={bits}")
    print(f"border prefixes={len(border)} M,B pairs={count} odd={odd} even={even}")
    check_valuations(h0, h1, h2)
    return 0


if __name__ == "__main__":
    sys.exit(main())
