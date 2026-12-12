#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <vector>
using namespace std;
using u = uint64_t;
using s = int64_t;
using I = __int128;
using Q = __uint128_t;
constexpr u P = (1ULL << 61) - 1;
constexpr int N = 23, M = 2048;
u mul(u a, u b) {
    Q t = Q(a) * b;
    u x = (u(t) & P) + u(t >> 61);
    return x >= P ? x - P : x;
}
u sub(u a, u b) {
    return a >= b ? a - b : P + a - b;
}
u powr(u a, u k) {
    u x = 1;
    for (; k; k >>= 1, a = mul(a, a))
        if (k & 1)
            x = mul(x, a);
    return x;
}
using Row = array<int, 254>;
template <int p>
bool reaches(const vector<Row> &H, const vector<int> &allowed, const Row &target) {
    vector<Row> basis(254);
    auto step = [&](Row v, bool insert) {
        for (int j = 0; j < 254; j++) {
            int a = (v[j] % p + p) % p;
            if (!a)
                continue;
            if (!basis[j][j]) {
                if (!insert)
                    return false;
                int b = 1;
                while (b * a % p != 1)
                    b++;
                for (int h = j; h < 254; h++)
                    basis[j][h] = b * (v[h] % p) % p;
                return false;
            }
            for (int h = j; h < 254; h++)
                v[h] -= a * basis[j][h];
        }
        return true;
    };
    for (int i : allowed)
        step(H[i], true);
    return step(target, false);
}

struct Audit {
    int G[N][N];
    s K[N][N], k;
    void inverse() {
        u T[N][2 * N] = {}, d = 1;
        for (int i = 0; i < N; i++) {
            for (int j = 0; j < N; j++)
                T[i][j] = (P + G[i][j]) % P;
            T[i][i + N] = 1;
        }
        for (int i = 0; i < N; i++) {
            u p = T[i][i];
            assert(p);
            d = mul(d, p);
            u f = powr(p, P - 2);
            assert(mul(p, f) == 1);
            for (int j = i; j < 2 * N; j++)
                T[i][j] = mul(T[i][j], f);
            for (int h = 0; h < N; h++)
                if (h != i) {
                    u a = T[h][i];
                    for (int j = i; j < 2 * N; j++)
                        T[h][j] = sub(T[h][j], mul(a, T[i][j]));
                }
        }
        assert(d == mul((1ULL << 44), k * k));
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++) {
                u a = mul(4 * k * k, T[i][j + N]);
                K[i][j] = a > P / 2 ? -s(P - a) : s(a);
            }
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++) {
                I dot = 0;
                for (int h = 0; h < N; h++)
                    dot += I(G[i][h]) * K[h][j];
                assert(dot == I(i == j) * 4 * k * k);
            }
    }
    using word = array<u, 4>;
    word basis[256]{};
    int top(const word &v) {
        for (int i = 3; i >= 0; i--)
            if (v[i])
                return 64 * i + 63 - countl_zero(v[i]);
        return -1;
    }
    bool reduce(word v, bool install) {
        for (;;) {
            int i = top(v);
            if (i == -1)
                return true;
            if (!(basis[i][i / 64] & (1ULL << (i % 64)))) {
                if (install)
                    basis[i] = v;
                return false;
            }
            for (int j = 0; j < 4; j++)
                v[j] ^= basis[i][j];
        }
    }
    vector<int> all;
    void test(int x) {
        I norm = 0;
        for (int i = 0; i < N; i++) {
            I sum = 0;
            for (int j = 0; j < N; j++)
                sum += (x >> j & 1) ? -K[i][j] : K[i][j];
            if (sum % (2 * k))
                return;
            norm += (x >> i & 1) ? -sum : sum;
        }
        if (norm != 4 * I(k) * k)
            return;
        all.push_back(x);
        word w{1};
        int pos = 1;
        for (int i = 1; i < N; i++)
            for (int j = 1; j <= i; j++, pos++)
                if ((x >> i) & (x >> j) & 1)
                    w[pos / 64] |= 1ULL << (pos % 64);
        reduce(w, true);
    }
    // Exact determinant cross-check. The previous positive Gram minor
    // gives the denominator for condensation, with a factor four per stage.
    void determinant() {
        s t[N][N];
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++)
                t[i][j] = G[i][j];
        s den = 4;
        for (int i = 0; i < N; i++) {
            s p = t[i][i];
            assert(p > 0);
            for (int a = i + 1; a < N; a++)
                for (int b = a; b < N; b++) {
                    I z = I(p) * t[a][b] - I(t[a][i]) * t[i][b];
                    I q = z / den;
                    assert(q * den == z && INT64_MIN <= q && q <= INT64_MAX);
                    t[a][b] = t[b][a] = s(q);
                }
            den = p;
        }
        assert(den == k * k);
    }
    // Final moment and conditional tests use the uncompressed coordinates.
    int extra() {
        const auto &cols = all;
        Row goal{};
        goal[0] = 23;
        int id = 1;
        for (int i = 0; i < 23; i++)
            for (int j = 0; j < i; j++)
                goal[id++] = G[i][j];
        vector<Row> terms;
        vector<int> ids;
        for (int x : cols) {
            Row r{};
            r[0] = 1;
            int i0 = 1;
            for (int i = 0; i < 23; i++)
                for (int j = 0; j < i; j++)
                    r[i0++] = 1 - 2 * ((x >> i ^ x >> j) & 1);
            ids.push_back(terms.size());
            terms.push_back(r);
        }

        if (!reaches<3>(terms, ids, goal))
            return 3;
        if (!reaches<101>(terms, ids, goal))
            return 4;
        if (!reaches<5>(terms, ids, goal))
            return 5;
        vector<int> reps;
        vector<int> rep(cols.size());
        vector<int> label(23);
        for (int i = 0; i < 23; i++) {
            label[i] = i;
            for (int j = 0; j < i; j++) {
                bool ok = true;
                for (int m = 0; m < 23; m++)
                    ok &= (G[i][m] - 20 * (m == i) == G[j][m] - 20 * (m == j));
                if (ok)
                    label[i] = label[j];
            }
        }
        vector<array<int, 23>> types;
        for (int i : ids) {
            array<int, 23> row{}, neg{};
            for (int j = 0; j < 23; j++) {
                row[label[j]] += 1 - 2 * (cols[i] >> j & 1);
                neg[label[j]] = -row[label[j]];
            }
            row = min(row, neg);
            auto p = find(types.begin(), types.end(), row);
            rep[i] = p - types.begin();
            if (p == types.end()) {
                types.push_back(row);
                reps.push_back(i);
            }
        }

        for (int i : reps) {
            I a[23]{};
            for (int z = 0; z < 23; z++)
                for (int j = 0; j < 23; j++)
                    a[z] += I(K[z][j]) * (1 - 2 * (cols[i] >> j & 1));
            vector<int> near;
            for (int j : ids) {
                I t = 0;
                for (int z = 0; z < 23; z++)
                    t += a[z] * (1 - 2 * (cols[j] >> z & 1));
                if (!t)
                    near.push_back(j);
            }
            auto rhs = goal;
            for (int j = 0; j < 254; j++)
                rhs[j] -= terms[i][j];

            if (reaches<3>(terms, near, rhs) && reaches<101>(terms, near, rhs) &&
                reaches<5>(terms, near, rhs))
                return 7;
        }
        return 6;
    }
    int run() {
        determinant();
        inverse();
        // One necessary congruence, a deterministic combination of the 23 rows.
        // Each half is a signed sum. No Gray code or incremental cut.
        s coeff[N] = {};
        s mod = 2 * k;
        for (int j = 0; j < N; j++)
            for (int i = 0; i < N; i++)
                coeff[j] = (coeff[j] + (K[i][j] % mod) * (i * i * 3571 + 13 * i + 79)) % mod;
        constexpr int B = 8192;
        int keys[M], next[M], head[B];
        fill(head, head + B, -1);
        auto slot = [](u x) { return (x ^ (x >> 13) ^ (x >> 26)) & (B - 1); };
        for (int m = 0; m < M; m++) {
            s v = 0;
            for (int j = 0; j < 11; j++)
                v += (m >> j & 1) ? -coeff[1 + j] : coeff[1 + j];
            keys[m] = (v % mod + mod) % mod;
            int h = slot(keys[m]);
            next[m] = head[h];
            head[h] = m;
        }
        for (int m = 0; m < M; m++) {
            s v = -coeff[0];
            for (int j = 0; j < 11; j++)
                v += (m >> j & 1) ? coeff[12 + j] : -coeff[12 + j];
            int key = (v % mod + mod) % mod;
            for (int l = head[slot(key)]; l != -1; l = next[l])
                if (keys[l] == key)
                    test((l << 1) | (m << 12));
        }
        if (all.size() < 23)
            return all.size() ? 1 : 0;
        word target{1};
        int pos = 1;
        for (int i = 1; i < N; i++)
            for (int j = 1; j <= i; j++, pos++) {
                int c = G[i][j] - G[0][i] - G[0][j] + N;
                assert(!(c % 4));
                if (c & 4)
                    target[pos / 64] |= 1ULL << (pos % 64);
            }
        return reduce(target, false) ? extra() : 2;
    }
};
int main() {
    int d, tot[8] = {}, hh = 0;
    long k;
    while (scanf(" S %ld %d", &k, &d) == 2) {
        Audit a{};
        a.k = k;
        assert(k >= 662671875 && k <= 711034613 && d >= 0 && d <= 2);
        int b[N];
        for (int i = 0; i < N; i++) {
            assert(scanf("%d", b + i) == 1);
            assert(b[i] > 0 && b[i] < (1 << 23) && (b[i] >> i & 1));
        }
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++) {
                assert((b[i] >> j & 1) == (b[j] >> i & 1));
                a.G[i][j] = (i == j ? N : ((b[i] >> j & 1) ? 3 : -1));
            }
        int changes[2];
        for (int z = 0; z < d; z++) {
            int m;
            assert(scanf("%d", &m) == 1);
            int i = m / N, j = m % N;
            assert(m >= 0 && i < N && i > j && (!z || m > changes[z - 1]));
            changes[z] = m;
            a.G[i][j] = a.G[j][i] = a.G[i][j] < 0 ? -5 : 7;
        }
        int f = a.run();
        tot[f]++;
        hh++;

        if (f == 7) {
            printf("LIVE %ld %zu", k, a.all.size());
            for (int j : b)
                printf(" %d", j);
            puts("");
            assert(k == 662671875 && !d && a.all.size() == 1382);
        }
    }
    assert(feof(stdin) && !ferror(stdin));
    printf("TOTAL %d", hh);
    for (int x : tot)
        printf(" %d", x);
    puts("");
}
