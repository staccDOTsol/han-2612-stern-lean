#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using i64 = std::int64_t;
constexpr int NMAX = 400;
constexpr std::array<i64, 3> primes{1000000007, 1000000009, 998244353};
using Sequence = std::array<i64, 2 * NMAX + 1>;

// Products of two reduced factors fit in 60 bits.
constexpr bool valid_prime(i64 p) {
    if (p < 2 || p >= (1LL << 30)) return false;
    for (i64 d = 2; d * d <= p; ++d)
        if (p % d == 0) return false;
    return true;
}

static_assert(valid_prime(primes[0]) && valid_prime(primes[1]) && valid_prime(primes[2]));
static_assert(primes[0] != primes[1] && primes[1] != primes[2] && primes[0] != primes[2]);

static Sequence stern() {
    Sequence s{};
    s[1] = 1;
    for (int k = 2; k <= 2 * NMAX; ++k) {
        s[k] = s[k / 2];
        if (k % 2) s[k] += s[k / 2 + 1];
        // Each summand is bounded by its index, and the indices sum to k.
        if (s[k] > k) throw std::runtime_error("Stern bound violated");
    }
    return s;
}

static i64 inverse(i64 pivot, i64 p) {
    i64 inv = 1, a = pivot;
    for (i64 e = p - 2; e > 0; e >>= 1) {
        if (e & 1) inv = inv * a % p;
        a = a * a % p;
    }
    if (inv * pivot % p != 1) throw std::runtime_error("noninvertible pivot");
    return inv;
}

// One elimination gives all leading determinants for this shift and prime.
// For size n, if the first n pivots stay inside rows [0,n), the signed pivot
// product is exactly the determinant of the leading n-by-n matrix. At the
// first swap crossing that boundary, the FIRST nonzero pivot search found
// only zeros in the remaining rows of that prefix. Its columns are dependent
// and its determinant is zero. Continue eliminating for the larger sizes.
static std::vector<i64> leading_minors(const Sequence& s, int shift, i64 p) {
    std::vector<std::array<i64, NMAX>> a(NMAX);
    for (int i = 0; i < NMAX; ++i)
        for (int j = 0; j < NMAX; ++j)
            a[i][j] = s[i + j + shift] % p;

    std::vector<i64> minors;
    i64 product = 1;
    int furthest = 0;
    for (int k = 0; k < NMAX; ++k) {
        int row = k;
        while (row < NMAX && a[row][k] == 0) ++row;
        if (row == NMAX) throw std::runtime_error("unexpected singular full matrix");
        furthest = std::max(furthest, row);
        if (row != k) {
            std::swap(a[k], a[row]);
            product = p - product;
        }
        product = product * a[k][k] % p;
        minors.push_back(furthest > k ? 0 : product);
        const i64 inv = inverse(a[k][k], p);
        for (int i = k + 1; i < NMAX; ++i) {
            const i64 factor = a[i][k] * inv % p;
            for (int j = k + 1; j < NMAX; ++j) {
                a[i][j] -= factor * a[k][j] % p;
                if (a[i][j] < 0) a[i][j] += p;
            }
        }
    }
    return minors;
}

// Independent integer expansion for the two expected candidates. With
// n <= 7 and shift <= 2, s(i+j+shift) <= 14. Even the absolute sum of
// all terms is bounded by 7! * 14^7 < 2^40.
static void check_exact(const Sequence& s, int shift, int n) {
    if (n < 1 || n > 7 || shift < 1 || shift > 2)
        throw std::runtime_error("candidate outside exact expansion bounds");
    std::vector<int> cols(n);
    std::iota(cols.begin(), cols.end(), 0);
    i64 det = 0;
    int terms = 0;
    do {
        i64 term = 1;
        for (int i = 0; i < n; ++i) {
            term *= s[i + cols[i] + shift];
            for (int j = 0; j < i; ++j)
                if (cols[j] > cols[i]) term = -term;
        }
        det += term;
        ++terms;
    } while (std::next_permutation(cols.begin(), cols.end()));
    int factorial = 1;
    for (int k = 2; k <= n; ++k) factorial *= k;
    if (terms != factorial || det != 0)
        throw std::runtime_error("exact determinant check failed");
    std::cout << "candidate " << shift << ' ' << n << " exact " << det
              << " terms " << terms << '\n';
}

static void scan() {
    const Sequence s = stern();
    std::array<std::array<std::vector<i64>, primes.size()>, 2> residues;
    std::size_t checks = 0;
    for (int shift = 1; shift <= 2; ++shift) {
        for (std::size_t j = 0; j < primes.size(); ++j) {
            auto& minors = residues[shift - 1][j];
            minors = leading_minors(s, shift, primes[j]);
            if (minors.size() != NMAX) throw std::runtime_error("incomplete scan");
            checks += minors.size();
        }
    }

    // Always evaluate all three primes. Any nonzero residue proves nonvanishing.
    // Three zeros imply divisibility by the product, so require exact expansion.
    std::cout << "stern";
    for (i64 x : s) std::cout << ' ' << x;
    std::cout << '\n';
    std::array<std::vector<int>, 2> candidates;
    int pairs = 0;
    for (int n = 1; n <= NMAX; ++n) {
        for (int shift = 1; shift <= 2; ++shift) {
            std::cout << "residue " << shift << ' ' << n;
            bool candidate = true;
            for (const auto& minors : residues[shift - 1]) {
                const i64 r = minors[n - 1];
                std::cout << ' ' << r;
                if (r != 0) candidate = false;
            }
            std::cout << '\n';
            if (candidate) candidates[shift - 1].push_back(n);
            ++pairs;
        }
    }
    if (pairs != 800 || checks != 2400) throw std::runtime_error("wrong scan counts");
    if (candidates[0] != std::vector<int>{4} || candidates[1] != std::vector<int>{7})
        throw std::runtime_error("unexpected modular candidate lists");
    std::cout << "primes";
    for (i64 p : primes) std::cout << ' ' << p;
    std::cout << "\nchecks " << pairs << ' ' << checks << '\n';
    for (int shift = 1; shift <= 2; ++shift)
        check_exact(s, shift, candidates[shift - 1].front());
    if (!std::cout.flush()) throw std::runtime_error("output failure");
}

int main(int argc, char**) {
    if (argc != 1) {
        std::cerr << "usage: scan_h1\n";
        return 2;
    }
    try {
        scan();
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
    return 0;
}
