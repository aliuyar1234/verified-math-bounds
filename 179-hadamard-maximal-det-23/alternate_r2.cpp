// An independent order-23 checker. No source shared with either search.
// Binary maximal minor of order 21. Optional short dimension test.
// All divisibility and positivity assertions are part of the proof.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <gmp.h>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Z = __int128;
using I = int64_t;
using U = uint64_t;
using B = uint32_t;
static_assert(sizeof(unsigned long) >= 8 && sizeof(long) >= 8);
constexpr int N = 23, M = 21;
int jobs;
I cutoff;
bool local;
auto clock_start = chrono::steady_clock::now();
I msec() {
    return chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - clock_start).count();
}
I small(Z x) {
    assert(INT64_MIN <= x && x <= INT64_MAX);
    return I(x);
}
B flag(int i) {
    return B(1) << i;
}
B all(int i) {
    return flag(i) - 1;
}
int first(B b) {
    return countr_zero(b);
}
B lowbit(B b) {
    return b & -b;
}
template <class Fn> void parallel(size_t begin, size_t end, size_t step, Fn fn) {
    // Only the size of the worker pool may change at a batch boundary.
    // The full index interval is still traversed by atomic increments.
    int active = jobs;
    if (const char *name = std::getenv("R2_BATCH_LIMIT")) {
        std::ifstream input(name);
        int limit = 0;
        input >> limit;
        assert(input && limit >= 1 && limit <= 8);
        active = min(active, limit);
    }
    atomic_size_t next{begin};
    auto go = [&](int w) {
        for (;;) {
            auto a = next.fetch_add(step);
            if (a >= end)
                break;
            for (auto i = a; i < min(a + step, end); ++i)
                fn(i, w);
        }
    };
    vector<thread> v;
    for (int id = 1; id < active && begin + step * id < end; ++id)
        v.emplace_back(go, id);
    go(0);
    for (auto &t : v)
        t.join();
}
U inverse(U d) {
    assert(d & 1);
    U x = 1;
    for (int t = 0; t < 6; ++t)
        x += x * (1 - d * x);
    return x;
}
struct Divide {
    I d;
    int val;
    U inv;
    void set(I a) {
        assert(a > 0);
        d = a;
        val = countr_zero(U(a));
        inv = inverse(U(a) >> val);
    }
    I operator()(Z a) const {
        I b = bit_cast<I>(inv * U(a >> val));
        assert(Z(b) * d == a);
        return b;
    }
};
// Parent is always binary by Theorem 2. Labels in a closed neighborhood
// include the vertex itself. A color is used only to propose comparisons.
struct Graph {
    B row[M]{};
    void add(int j, B s) {
        row[j] = flag(j) | s;
        for (; s; s &= s - 1)
            row[first(s)] |= flag(j);
    }
    void order(int r) {
        int p[M], keys[M];
        for (int i = 0; i < r; ++i) {
            keys[i] = -popcount(row[i]);
            for (int j = 0; j < r; ++j)
                if (row[i] == row[j])
                    keys[i] += N;
            int k = i;
            while (k && keys[p[k - 1]] < keys[i]) {
                p[k] = p[k - 1];
                --k;
            }
            p[k] = i;
        }
        Graph a;
        for (int i = 0; i < r; ++i)
            for (int j = 0; j < r; ++j)
                a.row[i] |= ((row[p[i]] >> p[j]) & 1) << j;
        *this = a;
    }
};
U scramble(U x) {
    x = (x ^ (x >> 32)) * 0xd6e8feb86659fd93ULL;
    x = (x ^ (x >> 32)) * 0xd6e8feb86659fd93ULL;
    return x ^ (x >> 32);
}
U signature(const Graph &g, int n, I d) {
    U names[M];
    for (int i = 0; i < n; ++i)
        names[i] = scramble(popcount(g.row[i]));
    U total = scramble(d);
    for (int i = 0; i < n; ++i) {
        U v = names[i] * 31;
        for (B e = g.row[i]; e; e &= e - 1)
            v += names[first(e)];
        total += scramble(v);
    }
    return total;
}
// Equality requires a complete adjacency-preserving bijection.
// Color collisions or an inconclusive comparison can only add work.
bool match_graph(const Graph &a, const Graph &b, int n) {
    B possible[M];
    for (int i = 0; i < n; ++i) {
        B m = 0;
        for (int j = 0; j < n; ++j)
            if (popcount(a.row[i]) == popcount(b.row[j]))
                m |= flag(j);
        if (!m)
            return false;
        possible[i] = m;
    }
    auto visit = [&](auto &recur, B remaining, B *opts) -> bool {
        if (!remaining)
            return true;
        int k = -1, smallest = 100;
        for (B y = remaining; y; y &= y - 1) {
            int i = first(y), t = popcount(opts[i]);
            if (!t)
                return false;
            if (t < smallest) {
                smallest = t;
                k = i;
                if (t == 1)
                    break;
            }
        }
        remaining ^= flag(k);
        for (B h = opts[k]; h; h &= h - 1) {
            int j = first(h);
            B on = b.row[j] ^ flag(j), off = ~b.row[j], next[M];
            bool ok = true;
            for (B y = remaining; y; y &= y - 1) {
                int i = first(y);
                next[i] = opts[i] & ((a.row[k] & flag(i)) ? on : off);
                if (!next[i]) {
                    ok = false;
                    break;
                }
            }
            if (ok && recur(recur, remaining, next))
                return true;
        }
        return false;
    };
    return visit(visit, all(n), possible);
}
struct Twins {
    B groups[M / 2];
    int count = 0;
    int prev[M];
    void make(const Graph &g, int n) {
        count = 0;
        for (B left = all(n); left;) {
            int i = first(left);
            B b = flag(i);
            prev[i] = -1;
            int last = i;
            for (B z = left & (left - 1); z; z &= z - 1) {
                int j = first(z);
                if (g.row[i] == g.row[j]) {
                    prev[j] = last;
                    last = j;
                    b |= flag(j);
                }
            }
            if (!has_single_bit(b))
                groups[count++] = b;
            left ^= b;
        }
    }
};
struct Digits {
    B bits = 0, pos = 0, neg = 0;
    int operator[](int i) const { return int(bits >> i & 1) + int(pos >> i & 1) - int(neg >> i & 1); }
    int marks() const { return popcount(pos | neg); }
    void set(int j, int t) {
        if (t > 0)
            bits |= flag(j);
        if (t == 2)
            pos |= flag(j);
        if (t < 0)
            neg |= flag(j);
    }
    template <bool binary = false> I dot(const I *w) const {
        I s = 0;
        for (B a = bits; a; a &= a - 1)
            s += w[first(a)];
        if constexpr (!binary) {
            for (B a = pos; a; a &= a - 1)
                s += w[first(a)];
            for (B a = neg; a; a &= a - 1)
                s -= w[first(a)];
        }
        return s;
    }
};
// Three elementary lower bounds, applied to additional principal
// submatrices as well as the chain. No matrix reduction modulo five.
// Let t be the number of formal differences. When v5(D)=t, the
// determinant of the quotient times the product of class sizes is the
// 5-unit part of D up to squares. A valuation bound suffices otherwise.
bool short_test;
struct Required {
    int t = 0, a = 0, b = 0, product = 1;
    void put(int m) {
        if (m <= 1)
            return;
        product = product * m % 5;
        int x = m - 1;
        t += x;
        if (x >= a) {
            b = a;
            a = x;
        } else
            b = max(b, x);
    }
    int number() const {
        if (a + b >= 5)
            return 5;
        if (a >= 2 && t >= 4)
            return 4;
        return min(3, t);
    }
};
// Even a subset of twin differences forces this dimension inequality.
// The unlisted rows are regarded as singletons. A return of 90 means
// that the optional split test may be skipped.
int space(const Required &look, int r, I d) {
    assert(d > 0 && r <= 22);
    int need = look.number();
    int room = 23 - r + look.t;
    if (room >= 2 * need + 2)
        return 90;
    int val = 0;
    while (d % 5 == 0) {
        ++val;
        d /= 5;
    }
    assert(val >= look.t);
    int h = (23 - r + val) / 2;
    if (val == look.t && room % 2 == 0) {
        int u = (d % 5) * look.product % 5;
        assert(u != 0);
        h -= u == 2 || u == 3;
    }
    if (h < need)
        return -1;
    return h > need ? 90 : h;
}
int upper(const Twins &v, int r, I d) {
    if (!short_test || !v.count)
        return 90;
    Required look;
    for (int i = 0; i < v.count; ++i)
        look.put(popcount(v.groups[i]));
    return space(look, r, d);
}
// Test the split of the old classes. With length supplied, also
// test their remaining differences on the enlarged principal matrix.
bool permits(const Twins &v, int cap, Digits q, int length = 0, I volume = 0) {
    if (!short_test || (cap >= 90 && !length))
        return true;
    Required r;
    bool broken = false;
    for (int j = 0; j < v.count; ++j) {
        B m = v.groups[j];
        if (q[first(m)] != q[bit_width(m) - 1])
            broken = true;
        if (!(q.pos | q.neg)) {
            r.put(popcount(m & q.bits));
            r.put(popcount(m & ~q.bits));
        } else {
            r.put(popcount(m & q.neg));
            r.put(popcount(m & ~(q.neg | q.bits)));
            r.put(popcount(m & q.pos));
            r.put(popcount(m & q.bits & ~q.pos));
        }
    }
    return (!broken || r.number() < cap) && (!length || space(r, length, volume) >= 0);
}

struct Endpoint {
    Digits u;
    I D, base;
    I image[M];
    void constant(int r, I d) {
        Z a = -d;
        for (int i = 0; i < r; ++i)
            a += image[i];
        assert(a % 4 == 0);
        base = small(a / 4);
    }
};
struct Step {
    I d, c[M], bias, limit;
    Divide divide;
};
I threshold(I d, int p) {
    mpz_t z;
    mpz_init_set_ui(z, d);
    mpz_pow_ui(z, z, p - 1);
    mpz_mul_ui(z, z, cutoff);
    mpz_root(z, z, p);
    assert(mpz_fits_slong_p(z));
    I result = mpz_get_si(z);
    mpz_clear(z);
    return result;
}
// Leading determinants, inverse numerators and the last row of
// each inverse numerator. See equations in section 4 of R2_REPORT.md.
struct Data {
    Graph g;
    Twins twins;
    I K[M][M], offset[M];
    Step path[M];
    I d;
    int r;
    void append(Digits u, I e, const I *v) {
        Step &h = path[r];
        h.d = e;
        h.divide.set(d);
        I w = -d;
        for (int i = 0; i < r; ++i) {
            w += v[i];
            h.c[i] = -v[i];
            for (int j = 0; j <= i; ++j)
                K[j][i] = K[i][j] = h.divide(Z(K[i][j]) * e + Z(v[i]) * v[j]);
            K[r][i] = K[i][r] = -v[i];
        }
        K[r][r] = d;
        assert(w % 4 == 0);
        h.bias = w / 4;
        g.add(r, u.bits);
        ++r;
        d = e;
    }
    void index() {
        twins.make(g, r);
        for (int i = 0; i < r; ++i) {
            I s = 0;
            for (int j = 0; j < r; ++j)
                s += K[i][j];
            assert(s % 4 == 0);
            offset[i] = -s / 4;
        }
    }
    void prepare(Graph b, int len) {
        b.order(len);
        r = 0;
        d = 4;
        for (int i = 0; i < len; ++i) {
            Digits u{b.row[i] & all(i)};
            I v[M];
            Z e = N * Z(d);
            for (int j = 0; j < i; ++j) {
                Z z = 0;
                for (int l = 0; l < i; ++l)
                    z += Z(4 * u[l] - 1) * K[j][l];
                assert(z % 4 == 0);
                v[j] = small(z / 4);
                e -= Z(v[j]) * (4 * u[j] - 1);
            }
            assert(e > 0 && e % 4 == 0);
            append(u, small(e / 4), v);
        }
        index();
    }
    // Reuse a computed order-19 chain in the existing coordinate order.
    void child(const Data &parent, const Endpoint &e) {
        r = parent.r;
        g = parent.g;
        d = parent.d;
        for (int i = 0; i < r; ++i) {
            path[i] = parent.path[i];
            copy_n(parent.K[i], i + 1, K[i]);
        }
        append(e.u, e.D, e.image);
        index();
    }
    bool fill(Endpoint &q, bool greedy) const {
        for (int j = 0; j < r; ++j) {
            I v = offset[j] + q.u.dot(K[j]);
            if (greedy && Z(v) * v + Z(q.D) * K[j][j] > Z(d) * d)
                return false;
            q.image[j] = v;
        }
        q.constant(r, d);
        return true;
    }
    template <bool binary, class Fn> void dfs(int i, I before, Digits u, Fn &fn) const {
        // Normalized bordered determinant for the leading prefix.
        const auto &t = path[i];
        I z = t.bias + u.dot<binary>(t.c);
        I old = t.divide.d;
        I middle = t.divide(Z(t.d) * before - Z(z) * z);
        int prev = twins.prev[i];
        auto put = [&](I trial, Digits a) {
            if (trial <= t.limit)
                return;
            if (i + 1 == r)
                fn(a, trial);
            else
                dfs<binary>(i + 1, trial, a, fn);
        };
        if constexpr (binary) {
            put(middle, u);
            if (prev < 0 || (u.bits & flag(prev)))
                put(middle - 2 * z - old, {u.bits | flag(i)});
        } else {
            int maxval = prev < 0 ? 2 : u[prev];
            B b = flag(i);
            if (maxval >= 0)
                put(middle, u);
            if (maxval >= 1)
                put(middle - 2 * z - old, {u.bits | b, u.pos, u.neg});
            if (u.marks() < 2) {
                put(middle + 2 * z - old, {u.bits, u.pos, u.neg | b});
                if (maxval == 2)
                    put(middle - 4 * z - 4 * old, {u.bits | b, u.pos | b, u.neg});
            }
        }
    }
    template <bool binary, class Fn> void enumerate(I limit, Fn fn) {
        for (int i = 0; i < r; ++i)
            path[i].limit = small(Z(limit) * path[i].d / d);
        dfs<binary>(0, N, {}, fn);
    }
};

// Hasse symbols for diagonal pivots, evaluated in the local square-class group.
// At two the code of 2^v*u is (v mod 2, the two nonconstant bits of u mod 8).
// At odd primes it is (v mod 2, quadratic character of u).
struct Prime {
    int p;
    U divide, lim;
    int chi[132]{};
    unsigned char symbol[8][8]{};
    uint16_t good[8][2]{};
    int get(U x) const {
        if (p == 2) {
            int v = countr_zero(x);
            return (v & 1) | ((x >> v) & 6);
        }
        int v = 0;
        while (x * divide <= lim) {
            v ^= 1;
            x *= divide;
        }
        return v | chi[x % p];
    }
    void init(int prime) {
        p = prime;
        int sz = p == 2 ? 8 : 4;
        if (p != 2) {
            divide = inverse(p);
            lim = UINT64_MAX / p;
            fill(chi, chi + p, 2);
            for (int j = 1; j < p; ++j)
                chi[(j * j) % p] = 0;
        }
        for (int x = 0; x < sz; ++x)
            for (int y = 0; y < sz; ++y) {
                int a = x & 1, b = y & 1, s = x >> 1, t = y >> 1;
                int k;
                if (p == 2)
                    k = s * t + a * t * (t + 1) / 2 + b * s * (s + 1) / 2;
                else
                    k = a * b * ((p - 1) / 2) + s * b + t * a;
                symbol[x][y] = k & 1;
            }
        for (int x = 0; x < sz; ++x)
            for (int y = 0; y < sz; ++y) {
                // Extra pivots y/x and 1/y have classes y xor x, y.
                int e = symbol[x][y ^ x] ^ symbol[y][y];
                good[x][e] |= 1 << y;
            }
    }
};
Prime primes[32];
struct Restrictions {
    struct Test {
        U divide, lim;
        uint16_t mask;
        int id;
    };
    Test any[32], even[32];
    int a = 0, b = 0;
    uint16_t two = 0;
    bool build(const Data &s, I d) {
        if (!local)
            return true;
        for (int k = 0; k < 32; ++k) {
            auto &q = primes[k];
            if (k && U(d) * q.divide > q.lim) {
                if (q.chi[q.p - d % q.p])
                    even[b++] = {q.divide, q.lim, 0, k};
                continue;
            }
            int prev = 0, eps = 0;
            for (int i = 0; i < 21; ++i) {
                int y = q.get(i < 20 ? s.path[i].d : d);
                eps ^= q.symbol[prev][prev ^ y];
                prev = y;
            }
            int mask = q.good[prev][eps];
            if (!mask)
                return false;
            if (!k)
                two = mask;
            else if (mask != 15)
                any[a++] = {q.divide, q.lim, uint16_t(mask), k};
        }
        return true;
    }
    bool ok(U e) const {
        if (!local)
            return true;
        if (!(two >> primes[0].get(e) & 1))
            return false;
        for (int j = 0; j < a; ++j) {
            auto &t = any[j];
            if (!(t.mask >> primes[t.id].get(e) & 1))
                return false;
        }
        for (int j = 0; j < b; ++j) {
            auto &t = even[j];
            U y = t.divide * e;
            if (y > t.lim)
                continue;
            bool odd = true;
            while (y * t.divide <= t.lim) {
                y *= t.divide;
                odd = !odd;
            }
            if (odd)
                return false;
        }
        return true;
    }
};

template <int m> struct Residues {
    bool good[m]{};
    void set() {
        for (U x = 0; x < m; ++x)
            good[(x * x) % m] = true;
    }
    bool possible(U a) const { return good[a % m]; }
};
Residues<64 * 3 * 3 * 5 * 7> filter1;
Residues<11 * 13 * 17 * 19> filter2;
Residues<23 * 29 * 31> filter3;
I square_root(I x) {
    if (!filter1.possible(x) || !filter2.possible(x) || !filter3.possible(x))
        return 0;
    U left = 662671875, right = 711034614;
    while (left + 1 < right) {
        U t = (left + right) / 2;
        if (t * t <= U(x))
            left = t;
        else
            right = t;
    }
    return left * left == U(x) ? left : 0;
}
struct Record {
    I root;
    B g[N];
    int num = 0;
    int change[2]{};
    void attach(int i, const Digits &d) {
        g[i] = d.bits | flag(i);
        for (B p = d.bits; p; p &= p - 1)
            g[first(p)] |= flag(i);
        for (B p = d.pos | d.neg; p; p &= p - 1) {
            assert(num < 2);
            change[num++] = i * N + first(p);
        }
    }
};
struct Totals {
    U count20 = 0, count21 = 0, ext = 0, tests = 0, pairs = 0, high = 0, probes = 0;
    vector<Record> result;
};
template <class Op> void placements(const Digits &u, Digits v, const B *parts, int len, Op &use) {
    // All relative arrangements of a second sorted profile in the first
    // one's split classes. The binary branch explicitly allocates losses.
    if (!u.marks() && !v.marks()) {
        auto walk = [&](auto &self, B y, int j) -> void {
            for (; j < len; ++j) {
                B a = parts[j] & u.bits & y, b = parts[j] & ~(u.bits | y);
                if (!a || !b)
                    continue;
                self(self, y, j + 1);
                do {
                    B x = flag(bit_width(a) - 1);
                    y ^= x | lowbit(b);
                    self(self, y, j + 1);
                    a ^= x;
                    b ^= lowbit(b);
                } while (a && b);
                return;
            }
            use(Digits{y});
        };
        walk(walk, v.bits, 0);
        return;
    }
    auto permute = [&](auto &self, Digits v, int at) -> void {
        for (; at < len; ++at) {
            B g = parts[at];
            int i = first(g), last = bit_width(g) - 1;
            if (v[i] == v[last] || u[i] == u[last])
                continue;
            int indices[M], vals[M], count = 0;
            for (B m = g; m; m &= m - 1) {
                indices[count] = first(m);
                vals[count++] = v[first(m)];
            }
            do {
                Digits x{v.bits & ~g, v.pos & ~g, v.neg & ~g};
                bool ordered = true;
                for (int h = 0; h < count; ++h) {
                    int j = indices[h];
                    if (h && u[j] == u[indices[h - 1]] && vals[h] > vals[h - 1]) {
                        ordered = false;
                        break;
                    }
                    x.set(j, vals[h]);
                }
                if (ordered)
                    self(self, x, at + 1);
            } while (prev_permutation(vals, vals + count));
            return;
        }
        use(v);
    };
    permute(permute, v, 0);
}
template <class Fn>
void partners(const Endpoint &u, const vector<Endpoint> &list, int start, I cap, const Twins &twins, Fn &fn) {
    B split[M / 2];
    int count = 0;
    for (int k = 0; k < twins.count; ++k) {
        B h = twins.groups[k];
        if (u.u[first(h)] != u.u[bit_width(h) - 1])
            split[count++] = h;
    }
    for (int j = start; j < int(list.size()); ++j) {
        auto &v = list[j];
        if (v.D <= cap)
            break;
        int b = u.u.marks() + v.u.marks();
        if (b > 2)
            continue;
        auto consume = [&](Digits value) { fn(v, value, b); };
        if (!count)
            consume(v.u);
        else
            placements(u.u, v.u, split, count, consume);
    }
}
// One 21-row core. Build every eligible profile over the common
// 20-row prefix, restoring all relative orders before pairing again.
struct Extension {
    const Data &base;  // 20 vertices
    const Endpoint &u; // distinguished 21st
    Graph graph;
    Twins twins;
    Totals &w;
    Restrictions check;
    vector<Endpoint> ends{};
    I diagonal[M]{}, lower{};
    Divide div{};
    // For each pair, the four choices of mutual entry give values
    // of a quadratic. Only the constant term requires division.
    void finish() {
        auto &list = ends;
        I d = u.D;
        Z threshold = Z(d) * cutoff;
        if (list.empty())
            return;
        sort(list.begin(), list.end(), [](auto &a, auto &b) { return a.D > b.D; });
        Divide by;
        by.set(d);
        for (int i = 0; i < int(list.size()); ++i) {
            auto &x = list[i];
            if (Z(x.D) * x.D <= threshold)
                break;
            I lim = small(threshold / x.D);
            auto add = [&](const Endpoint &y, Digits v, int marks) {
                ++w.pairs;
                I z = x.base - v.dot(x.image);
                Z q = Z(x.D) * y.D - Z(z) * z;
                I f = by(q);
                auto emit = [&](I value, int t) {
                    if (value <= cutoff)
                        return;
                    ++w.high;
                    if (auto k = square_root(value)) {
                        Record c{};
                        c.root = k;
                        copy_n(graph.row, 21, c.g);
                        c.attach(21, x.u);
                        Digits a = v;
                        a.set(21, t);
                        c.attach(22, a);
                        w.result.push_back(c);
                    }
                };
                emit(f, 0);
                emit(f - 2 * z - d, 1);
                if (marks < 2) {
                    emit(f + 2 * z - d, -1);
                    emit(f - 4 * z - 4 * d, 2);
                }
            };
            partners(x, list, i, lim, twins, add);
        }
    }
    void run(const vector<Endpoint> &pool) {
        twins.make(graph, 21);
        int cap = upper(twins, 21, u.D);
        if (cap < 0)
            return;
        ++w.count21;
        if (!check.build(base, u.D))
            return;
        div.set(base.d);
        I e = u.D, d = base.d;
        I mx = 0;
        for (int i = 0; i < 20; ++i) {
            diagonal[i] = div(Z(e) * base.K[i][i] + Z(u.image[i]) * u.image[i]);
            mx = max(mx, diagonal[i]);
        }
        assert(mx <= d);
        lower = small(Z(cutoff) * d / e);
        I limit = small(Z(lower) * d / e);
        I upper = small(Z(e) * e / d);
        int start =
            lower_bound(pool.begin(), pool.end(), e, [](auto &v, I a) { return v.D > a; }) - pool.begin();
        int prev = twins.prev[20];
        auto test = [&](const Endpoint &v, Digits b, int changes) {
            ++w.tests;
            I z = u.base - b.dot(u.image);
            I q = div(Z(e) * v.D - Z(z) * z);
            int hi = prev < 0 ? 2 : b[prev];
            auto add = [&](I p, int t) {
                if (p <= lower || p > upper || t > hi)
                    return;
                ++w.probes;
                if (!check.ok(p))
                    return;
                I m = z + t * d;
                if (Z(p) * d + Z(m) * m > Z(e) * e)
                    return;
                Endpoint x{};
                x.D = p;
                x.image[20] = m;
                x.u = b;
                x.u.set(20, t);
                if (!permits(twins, cap, x.u, 22, p))
                    return;
                // b and v.u are permutations within old twin classes.
                // K acts there on differences by d/5.
                for (int i = 0; i < 20; ++i) {
                    I y = v.image[i];
                    int diff = b[i] - v.u[i];
                    if (diff) {
                        assert(d % 5 == 0);
                        y += diff * (d / 5);
                    }
                    // Apply the bordered inverse to the profile
                    // without expanding that inverse as a matrix.
                    I a = div(Z(e) * y - Z(u.image[i]) * m);
                    if (Z(a) * a + Z(p) * diagonal[i] > Z(e) * e)
                        return;
                    x.image[i] = a;
                }
                x.constant(21, e);
                ends.push_back(x);
                ++w.ext;
            };
            add(q, 0);
            add(q - 2 * z - d, 1);
            if (changes < 2) {
                add(q + 2 * z - d, -1);
                add(q - 4 * z - 4 * d, 2);
            }
        };
        partners(u, pool, start, limit, base.twins, test);
        finish();
    }
};

struct Branch {
    Graph g;
    Endpoint v;
};
vector<Branch> children(Data &s) {
    vector<Branch> list;
    int cap = upper(s.twins, s.r, s.d);
    if (cap < 0)
        return list;
    s.enumerate<true>(threshold(s.d, N - s.r), [&](Digits a, I d) {
        if (!permits(s.twins, cap, a))
            return;
        Endpoint v{};
        v.u = a;
        v.D = d;
        if (!s.fill(v, true))
            return;
        Graph b = s.g;
        b.add(s.r, a.bits);
        list.push_back(Branch{b, v});
    });
    sort(list.begin(), list.end(), [](auto &x, auto &y) { return x.v.D > y.v.D; });
    size_t written = 0;
    for (size_t j = 0; j < list.size(); ++j) {
        bool discard = false;
        for (size_t i = written; i && list[i - 1].v.D == list[j].v.D; --i) {
            if (match_graph(list[i - 1].g, list[j].g, s.r + 1)) {
                discard = true;
                break;
            }
        }
        if (!discard) {
            if (written != j)
                list[written] = list[j];
            ++written;
        }
    }
    list.resize(written);
    return list;
}
void solve(Graph b, Totals &w) {
    Data A{};
    A.prepare(b, 19);
    for (const auto &c : children(A)) {
        ++w.count20;
        Data D{};
        D.child(A, c.v);
        auto selected = children(D);
        if (selected.empty())
            continue;
        I top = selected.front().v.D;
        I bound = small((Z(cutoff) * D.d / top) * D.d / top);
        vector<Endpoint> pool;
        D.enumerate<false>(bound, [&](Digits y, I d) {
            if (d > top)
                return;
            Endpoint row{};
            row.u = y;
            row.D = d;
            if (!permits(D.twins, 90, y, 21, d))
                return;
            D.fill(row, false);
            pool.push_back(row);
        });
        sort(pool.begin(), pool.end(), [](auto &x, auto &y) { return x.D > y.D; });
        for (auto &c2 : selected) {
            Extension q{D, c2.v, c2.g, {}, w, {}, {}, {}, {}, {}};
            q.run(pool);
        }
    }
}
struct Key {
    U sig;
    Graph g;
};
vector<Graph> grow(int r, const vector<Graph> &parents) {
    vector<vector<Key>> buckets(jobs);
    parallel(0, parents.size(), 16, [&](size_t k, int j) {
        Data A{};
        A.prepare(parents[k], r);
        A.enumerate<true>(threshold(A.d, N - r), [&](Digits p, I e) {
            Endpoint row{};
            row.u = p;
            row.D = e;
            if (!A.fill(row, true))
                return;
            Graph g = A.g;
            g.add(r, p.bits);
            buckets[j].push_back({signature(g, r + 1, e), g});
        });
    });
    size_t total = 0;
    for (auto &b : buckets)
        total += b.size();
    vector<Key> q;
    q.reserve(total);
    for (auto &b : buckets) {
        q.insert(q.end(), b.begin(), b.end());
        vector<Key>{}.swap(b);
    }
    sort(q.begin(), q.end(), [](auto &a, auto &b) { return a.sig < b.sig; });
    vector<Graph> v;
    v.reserve(q.size() / 2);
    size_t first = 0;
    for (size_t i = 0; i < q.size(); ++i) {
        if (i == 0 || q[i].sig != q[i - 1].sig)
            first = v.size();
        bool found = false;
        for (size_t j = first; j < v.size(); ++j)
            if (match_graph(q[i].g, v[j], r + 1)) {
                found = true;
                break;
            }
        if (!found)
            v.push_back(q[i].g);
    }
    cout << "LEVEL " << r + 1 << " " << total << " " << v.size() << " " << msec() << endl;
    return v;
}
int main(int argc, char **argv) {
    assert(argc == 4 || argc == 7);
    I k = atoll(argv[1]);
    assert(k >= 662671875 && k <= 711034613);
    cutoff = k * k - (k == 662671875);
    jobs = atoi(argv[2]);
    assert(jobs >= 1 && jobs <= 8);
    string mode = argv[3];
    assert(mode == "local" || mode == "raw" || mode == "short");
    local = mode != "raw";
    short_test = mode == "short";
    int count = 0;
    for (int p = 2; p <= 131; ++p) {
        bool prime = true;
        for (int f = 2; f * f <= p; ++f)
            prime &= p % f != 0;
        if (prime) {
            assert(count < 32);
            primes[count++].init(p);
        }
    }
    assert(count == 32);
    filter1.set();
    filter2.set();
    filter3.set();
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    vector<Graph> v;
    Graph b;
    b.add(0, 0);
    v.push_back(b);
    for (int r = 1; r < 19; ++r)
        v = grow(r, v);
    // Optional disjoint ranges of an isomorphism-invariant residue.
    // All preceding levels are still generated independently in every run.
    if (argc == 7) {
        U total = atoll(argv[4]), lo = atoll(argv[5]), hi = atoll(argv[6]);
        assert(lo < hi && hi <= total && total <= 1024);
        erase_if(v, [&](const Graph &g) {
            U z = signature(g, 19, 0) % total;
            return z < lo || z >= hi;
        });
        cout << "RANGE " << total << " " << lo << " " << hi << " " << v.size() << endl;
    }
    vector<Totals> workers(jobs);
    size_t batch = max(size_t(2000), v.size() / 80);
    for (size_t first = 0; first < v.size(); first += batch) {
        size_t end = min(v.size(), first + batch);
        parallel(first, end, 1, [&](size_t j, int w) { solve(v[j], workers[w]); });
        Totals a{};
        U cnt = 0;
        for (auto &w : workers) {
            a.count20 += w.count20;
            a.count21 += w.count21;
            a.tests += w.tests;
            a.probes += w.probes;
            a.ext += w.ext;
            a.pairs += w.pairs;
            a.high += w.high;
            cnt += w.result.size();
        }
        cout << "STATS " << end << " " << v.size() << " " << a.count20 << " " << a.count21 << " " << a.tests
             << " " << a.probes << " " << a.ext << " " << a.pairs << " " << a.high << " " << cnt << " "
             << msec() << endl;
    }
    U total = 0;
    for (auto &w : workers)
        for (auto &a : w.result) {
            ++total;
            cout << "S " << a.root << " " << a.num;
            for (B q : a.g)
                cout << " " << q;
            for (int h = 0; h < a.num; ++h)
                cout << " " << a.change[h];
            cout << "\n";
        }
    cout << "END " << total << " " << msec() << endl;
}
