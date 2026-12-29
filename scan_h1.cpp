#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;

using i64 = long long;
using i128 = __int128_t;
using u64 = unsigned long long;

static inline i64 mod_pow(i64 a, i64 e, i64 mod) {
    i64 r = 1;
    a %= mod;
    if (a < 0) a += mod;
    while (e > 0) {
        if (e & 1) r = (i128)r * a % mod;
        a = (i128)a * a % mod;
        e >>= 1;
    }
    return r;
}

static i64 det_mod(const vector<i64>& s, int n, int shift, i64 mod) {
    vector<i64> A(n * n);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            A[i * n + j] = s[i + j + shift] % mod;
    i64 det = 1;
    for (int k = 0; k < n; k++) {
        int piv = -1;
        for (int r = k; r < n; r++) {
            if (A[r * n + k] != 0) { piv = r; break; }
        }
        if (piv == -1) return 0;
        if (piv != k) {
            for (int c = k; c < n; c++) swap(A[k * n + c], A[piv * n + c]);
            det = (mod - det) % mod;
        }
        i64 p = A[k * n + k];
        det = (i128)det * p % mod;
        i64 inv = mod_pow(p, mod - 2, mod);
        for (int r = k + 1; r < n; r++) {
            i64 f = A[r * n + k];
            if (f == 0) continue;
            f = (i128)f * inv % mod;
            for (int c = k; c < n; c++) {
                i64 val = A[r * n + c] - (i128)f * A[k * n + c] % mod;
                if (val < 0) val += mod;
                A[r * n + c] = val;
            }
        }
    }
    return det;
}

int main() {
    const int NMAX = 400;
    const int SMAX = 2 * NMAX + 10;
    vector<i64> s(SMAX, 0);
    s[1] = 1;
    for (int i = 1; i * 2 < SMAX; i++) {
        s[2 * i] = s[i];
        if (2 * i + 1 < SMAX) s[2 * i + 1] = s[i] + s[i + 1];
    }
    const i64 P1 = 1000000007LL;
    const i64 P2 = 1000000009LL;
    const i64 P3 = 998244353LL;

    vector<int> h1_zeros, h2_zeros;
    for (int n = 1; n <= NMAX; n++) {
        i64 d1 = det_mod(s, n, 1, P1);
        i64 d2 = (d1 == 0) ? det_mod(s, n, 1, P2) : 1;
        i64 d3 = (d1 == 0 && d2 == 0) ? det_mod(s, n, 1, P3) : 1;
        if (d1 == 0 && d2 == 0 && d3 == 0) h1_zeros.push_back(n);

        i64 e1 = det_mod(s, n, 2, P1);
        i64 e2 = (e1 == 0) ? det_mod(s, n, 2, P2) : 1;
        i64 e3 = (e1 == 0 && e2 == 0) ? det_mod(s, n, 2, P3) : 1;
        if (e1 == 0 && e2 == 0 && e3 == 0) h2_zeros.push_back(n);
    }
    cout << "H1 zeros (mod P1,P2,P3) in [1," << NMAX << "]:";
    for (int x : h1_zeros) cout << " " << x;
    cout << "\n";
    cout << "H2 zeros (mod P1,P2,P3) in [1," << NMAX << "]:";
    for (int x : h2_zeros) cout << " " << x;
    cout << "\n";
    return 0;
}
