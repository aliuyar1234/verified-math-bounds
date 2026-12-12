// Independent raw column audit. No headers shared with the generators.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Z = __int128;
using L = int64_t;
using Bits = uint32_t;
constexpr int N = 23;
L exact(Z a) {
    assert(a >= numeric_limits<L>::min() && a <= numeric_limits<L>::max());
    return L(a);
}
int one(Bits x, int i) {
    return 1 - 2 * int((x >> i) & 1);
}
struct Col {
    Bits bits;
    L w[N];
    int type;
};
struct Raw {
    int n;
    L k;
    int G[N][N];
    L K[N][N];
    vector<Col> vectors;
    void read() {
        int dep;
        cin >> k >> dep;
        assert(cin && k > 0 && k <= 711034613 && dep >= 0 && dep <= 2);
        for (int i = 0; i < n; ++i) {
            Bits u;
            cin >> u;
            assert(cin && (u >> i & 1) && (u >> n) == 0);
            for (int j = 0; j < n; ++j) {
                G[i][j] = (i == j ? n : 4 * int((u >> j) & 1) - 1);
                if (j < i)
                    assert(G[i][j] == G[j][i]);
            }
        }
        for (int t = 0; t < dep; ++t) {
            int pair;
            cin >> pair;
            assert(cin && pair >= 0 && pair < n * n);
            int i = pair / n, j = pair % n;
            assert(i > j);
            assert(G[i][j] == -1 || G[i][j] == 3);
            G[i][j] = G[j][i] = (G[i][j] == 3 ? 7 : -5);
        }
    }
    // Fraction-free Gauss-Jordan on [G | 4 I], starting divisor 4.
    void inverse() {
        L a[N][2 * N];
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                a[i][j] = G[i][j];
                a[i][j + n] = 4 * (i == j);
            }
        L d = 4;
        for (int i = 0; i < n; ++i) {
            L p = a[i][i];
            assert(p > 0);
            for (int j = 0; j < n; ++j)
                if (i != j) {
                    L q = a[j][i];
                    for (int t = 0; t < 2 * n; ++t) {
                        Z r = Z(p) * a[j][t] - Z(q) * a[i][t];
                        L x = exact(r / d);
                        assert(Z(x) * d == r);
                        a[j][t] = x;
                    }
                }
            d = p;
        }
        assert(d == k * k);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                assert(a[i][j] == (i == j ? d : 0));
                K[i][j] = a[i][n + j];
                assert(K[i][j] == a[j][n + i]);
            }
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                Z v = 0;
                for (int t = 0; t < n; ++t)
                    v += Z(G[i][t]) * K[t][j];
                assert(v == (i == j ? 4 * Z(d) : 0));
            }
    }
    // Absolute column normalization fixes the first entry. The
    // congruence is a consequence of divisibility of sign cofactors.
    void collect(Bits u) {
        Col y{};
        y.bits = u;
        Z v = 0;
        for (int i = 0; i < n; ++i) {
            Z q = 0;
            for (int j = 0; j < n; ++j)
                q += one(u, j) * Z(K[i][j]);
            if (q % (2 * k))
                return;
            y.w[i] = exact(q / (2 * k));
            v += one(u, i) * q;
        }
        assert(v == 4 * Z(k) * k);
        vectors.push_back(y);
    }
    // All 2^(n-1) individual sign columns with first entry positive.
    // Match a linear congruence, then evaluate the exact weighted cuts.
    void columns() {
        int selected = -1;
        L best = k + 1;
        Z tot = 0;
        L sums[N];
        for (int i = 0; i < n; ++i) {
            L g = k;
            Z s = 0;
            for (int j = 0; j < n; ++j) {
                s += K[i][j];
                if (j)
                    g = gcd(g, K[i][j] % k);
            }
            if (g < best) {
                best = g;
                selected = i;
            }
            sums[i] = exact(s);
            tot += s;
            if (s % 2)
                return;
        }
        if (tot % 4)
            return;
        Z target = tot / 4 - Z(k) * k;
        int a = (n - 1) / 2;
        assert(n == 2 * a + 1 && a <= 11);
        int M = 1 << a;
        constexpr int MAXH = 2048;
        L val[2][MAXH];
        Z cut[2][MAXH];
        for (int h = 0; h < 2; ++h) {
            int offset = 1 + h * a;
            val[h][0] = 0;
            cut[h][0] = 0;
            for (int m = 1; m < M; ++m) {
                int u = m & (m - 1), i = offset + countr_zero(unsigned(m));
                val[h][m] = (val[h][u] + K[selected][i] % k + k) % k;
                Z z = cut[h][u] + sums[i] - K[i][i];
                for (int y = u; y; y &= y - 1)
                    z -= 2 * Z(K[i][offset + countr_zero(unsigned(y))]);
                cut[h][m] = z;
            }
        }
        constexpr int B = 4096;
        auto bin = [](L x) { return (uint64_t(x) * 11400714819323198485ULL) >> 52; };
        int head[B], next[MAXH];
        fill(head, head + B, -1);
        for (int y = 0; y < M; ++y) {
            int h = bin(val[1][y]);
            next[y] = head[h];
            head[h] = y;
        }
        L rhs = (sums[selected] / 2 % k + k) % k;
        Z cross[11]{};
        for (int i = 0; i < M; ++i) {
            int x = i ^ (i >> 1);
            if (i) {
                int j = countr_zero(unsigned(i)), s = (x >> j & 1) ? 1 : -1;
                for (int l = 0; l < a; ++l)
                    cross[l] += s * Z(K[1 + j][1 + a + l]);
            }
            L need = rhs - val[0][x];
            if (need < 0)
                need += k;
            for (int y = head[bin(need)]; y >= 0; y = next[y])
                if (val[1][y] == need) {
                    Z z = cut[0][x] + cut[1][y];
                    for (int t = y; t; t &= t - 1)
                        z -= 2 * cross[countr_zero(unsigned(t))];
                    if (z == target)
                        collect((Bits(x) << 1) | (Bits(y) << (1 + a)));
                }
        }
    }
    int m;
    vector<vector<int>> images;
    vector<int> goal;
    vector<int> rep;
    void project() {
        // Use all raw columns. Reduce only the moment equations by summing
        // over classes whose transpositions preserve G.
        int owner[N];
        m = 0;
        for (int i = 0; i < n; ++i) {
            int j = 0;
            for (; j < i; ++j) {
                bool ok = true;
                for (int x = 0; x < n; ++x)
                    ok &= G[i][x] - (i == x) * (n - 3) == G[j][x] - (j == x) * (n - 3);
                if (ok)
                    break;
            }
            owner[i] = j == i ? m++ : owner[j];
        }
        int A[N][N]{};
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                A[owner[i]][owner[j]] += G[i][j];
        goal = {n};
        for (int i = 0; i < m; ++i)
            for (int j = 0; j <= i; ++j)
                goal.push_back(A[i][j]);
        map<vector<int>, int> lookup;
        for (int h = 0; h < int(vectors.size()); ++h) {
            Col &c = vectors[h];
            vector<int> b(m);
            for (int i = 0; i < n; ++i)
                b[owner[i]] += one(c.bits, i);
            for (int v : b)
                if (v) {
                    if (v < 0)
                        for (int &x : b)
                            x = -x;
                    break;
                }
            auto [it, ins] = lookup.emplace(b, lookup.size());
            c.type = it->second;
            if (!ins)
                continue;
            rep.push_back(h);
            vector<int> p = {1};
            for (int i = 0; i < m; ++i)
                for (int j = 0; j <= i; ++j)
                    p.push_back(b[i] * b[j]);
            images.push_back(p);
        }
    }
    // Every realization has to satisfy the projected matrix identity
    // modulo 31. An inconsistent system suffices for exclusion.
    bool possible(const vector<int> &ids, const vector<int> &need) {
        constexpr int p = 31;
        vector<vector<int>> basis(need.size());
        auto reduce = [&](vector<int> v) {
            for (int &x : v)
                x = (x % p + p) % p;
            for (int j = 0; j < int(v.size()); ++j)
                if (int x = v[j]) {
                    auto &b = basis[j];
                    if (b.empty()) {
                        int a = 1;
                        while (x * a % p != 1)
                            ++a;
                        for (int &y : v)
                            y = y * a % p;
                        b = std::move(v);
                        return false;
                    }
                    for (int l = j; l < int(v.size()); ++l)
                        v[l] = (v[l] + (p - x) * b[l]) % p;
                }
            return true;
        };
        for (int i : ids)
            reduce(images[i]);
        return reduce(need);
    }
    string check() {
        inverse();
        columns();
        if (vectors.empty())
            return "none";
        if (vectors.size() < size_t(n))
            return "few";
        project();
        int r = images.size();
        vector<int> ids(r);
        iota(ids.begin(), ids.end(), 0);
        if (!possible(ids, goal))
            return "span";
        vector<vector<char>> compat(r, vector<char>(r, 0));
        // A type is an orbit under the within-class row permutations
        // and column negation. Fix its representative and use all raw
        // vectors as partners, checking exact inverse orthogonality.
        for (int i = 0; i < r; ++i) {
            const auto &v = vectors[rep[i]];
            for (const auto &c : vectors) {
                Z x = 0;
                for (int j = 0; j < n; ++j)
                    x += Z(v.w[j]) * one(c.bits, j);
                if (x == 0)
                    compat[i][c.type] = 1;
            }
        }
        for (int i = 0; i < r; ++i)
            for (int j = 0; j < r; ++j)
                assert(compat[i][j] == compat[j][i]);
        for (;;) {
            vector<int> keep;
            for (int i : ids) {
                vector<int> near;
                for (int j : ids)
                    if (compat[i][j])
                        near.push_back(j);
                vector<int> rem = goal;
                for (int h = 0; h < int(rem.size()); ++h)
                    rem[h] -= images[i][h];
                if (possible(near, rem))
                    keep.push_back(i);
            }
            if (keep.empty())
                return "neighborhood";
            if (keep == ids)
                return "live";
            ids = std::move(keep);
        }
    }
};
int main(int argc, char **argv) {
    assert(argc == 2);
    int n = atoi(argv[1]);
    assert(n == 15 || n == 19 || n == 23);
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int index = 0;
    string tag;
    while (cin >> tag) {
        assert(tag == "S");
        Raw r{};
        r.n = n;
        r.read();
        string reason = r.check();
        cout << ++index << " " << r.k << " " << reason << " " << r.vectors.size() << " " << r.rep.size();
        if (reason == "live")
            for (const auto &c : r.vectors)
                cout << " " << c.bits;
        cout << "\n";
    }
    assert(cin.eof() && index > 0);
}
