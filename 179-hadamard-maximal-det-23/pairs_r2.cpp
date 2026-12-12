// Exact independent search by a maximum principal minor.
// Descriptions of all surviving squares are passed to signs_r2.py.
#include "core_r2.hpp"
#include <gmp.h>

static_assert(sizeof(unsigned long) >= 8, "GMP _ui calls require a 64-bit unsigned long");

bool sieve, rank_test, shared_profiles;
// Off-diagonal alphabet z = -1+4u, u in {-1,0,1,2}.
// g stores u>0, e marks -1 or 2. Diagonal markers are 1 and 0.
struct Marks {
    Graph g, e;
    int val(int i, int j) const {
        return g.r[i] & bit(j) ? (e.r[i] & bit(j) ? 2 : 1) : (e.r[i] & bit(j) ? -1 : 0);
    }
    bool twin(int i, int j) const { return g.r[i] == g.r[j] && e.r[i] == e.r[j]; }
    void edge(int i, int j, int z) {
        if (z > 0) {
            g.r[i] |= bit(j);
            g.r[j] |= bit(i);
        }
        if (z < 0 || z > 1) {
            e.r[i] |= bit(j);
            e.r[j] |= bit(i);
        }
    }
    void add(int i, Mask p, Mask plus, Mask minus) {
        g.r[i] = p | bit(i);
        e.r[i] = plus | minus;
        for (; p; p &= p - 1)
            g.r[low(p)] |= bit(i);
        for (Mask z = plus | minus; z; z &= z - 1)
            e.r[low(z)] |= bit(i);
    }
    int depth(int r) const {
        int d = 0;
        for (int i = 0; i < r; ++i)
            d += popcount(e.r[i]);
        return d / 2;
    }
};
struct Enc {
    Packed g, e;
    bool operator==(const Enc &b) const = default;
    bool operator<(const Enc &b) const { return g == b.g ? e < b.e : g < b.g; }
    Marks decode(int f) const {
        Marks a{g.unpack(f), e.unpack(f)};
        for (int i = 0; i < f; ++i)
            a.e.r[i] ^= bit(i);
        return a;
    }
};
struct EncHash {
    size_t operator()(const Enc &z) const { return mix64(z.g.hash() + 0x9e3779b97f4a7c15ULL * z.e.hash()); }
};
struct Color {
    const Marks &a;
    int f;
    Enc best{};
    bool done = false;
    using Cells = array<Mask, MAXN>;
    void refine(Cells cells, int l) {
        for (;;) {
            Cells out{};
            int count = 0;
            u64 key[MAXN];
            for (int j = 0; j < l; ++j) {
                if (has_single_bit(cells[j])) {
                    out[count++] = cells[j];
                    continue;
                }
                int first = count;
                for (Mask z = cells[j]; z; z &= z - 1) {
                    int i = low(z);
                    u64 v = 0;
                    for (int t = 0; t < l; ++t) {
                        Mask p = cells[t] & a.g.r[i], q = cells[t] & a.e.r[i];
                        v = v * 1000000007 + popcount(p) + 32 * popcount(q) + 1024 * popcount(p & q);
                    }
                    int k = first;
                    while (k < count && key[k] > v)
                        ++k;
                    if (k < count && key[k] == v) {
                        out[k] |= bit(i);
                        continue;
                    }
                    for (int b = count; b > k; --b) {
                        out[b] = out[b - 1];
                        key[b] = key[b - 1];
                    }
                    key[k] = v;
                    out[k] = bit(i);
                    ++count;
                }
            }
            if (count == l)
                break;
            l = count;
            cells = out;
        }
        auto swap_ok = [&](int i, int j) {
            Mask m = ~(bit(i) | bit(j));
            return (((a.g.r[i] ^ a.g.r[j]) | (a.e.r[i] ^ a.e.r[j])) & m) == 0;
        };
        int inv[MAXN], ord[MAXN], k = 0;
        for (int i = 0; i < l; ++i) {
            int v = low(cells[i]);
            bool eq = true;
            for (Mask z = cells[i]; z; z &= z - 1)
                if (!swap_ok(v, low(z))) {
                    eq = false;
                    break;
                }
            if (!eq) {
                for (Mask z = cells[i]; z; z &= z - 1) {
                    int j = low(z);
                    bool dup = false;
                    for (Mask u = cells[i] & ones(j); u; u &= u - 1)
                        if (swap_ok(j, low(u))) {
                            dup = true;
                            break;
                        }
                    if (dup)
                        continue;
                    Cells b = cells;
                    for (int t = l; t > i + 1; --t)
                        b[t] = cells[t - 1];
                    b[i] = bit(j);
                    b[i + 1] = cells[i] ^ bit(j);
                    refine(b, l + 1);
                }
                return;
            }
            for (Mask z = cells[i]; z; z &= z - 1) {
                ord[k] = low(z);
                inv[ord[k]] = k;
                ++k;
            }
        }
        Marks b;
        for (int i = 0; i < f; ++i) {
            int j = ord[i];
            for (Mask z = a.g.r[j]; z; z &= z - 1)
                b.g.r[i] |= bit(inv[low(z)]);
            for (Mask z = a.e.r[j]; z; z &= z - 1)
                b.e.r[i] |= bit(inv[low(z)]);
        }
        Enc c{Packed(b.g, f), Packed(b.e, f)};
        if (!done || c < best)
            best = c;
        done = true;
    }
};
Enc forest(const Marks &a, int f) {
    Enc parts[MAXN];
    int lens[MAXN], count = 0;
    for (Mask left = ones(f); left;) {
        Mask seen = 0, todo = left & -left;
        while (todo) {
            seen |= todo;
            Mask reach = 0;
            for (; todo; todo &= todo - 1)
                reach |= a.g.r[low(todo)] | a.e.r[low(todo)];
            todo = reach & ~seen;
        }
        left ^= seen;
        int k = popcount(seen);
        Enc c{};
        bool complete = true, exceptional = false;
        for (Mask z = seen; z; z &= z - 1) {
            if (a.g.r[low(z)] != seen)
                complete = false;
            if (a.e.r[low(z)])
                exceptional = true;
        }
        if (complete && !exceptional) {
            Graph b;
            fill(b.r, b.r + k, ones(k));
            c.g = Packed(b, k);
        } else {
            int m[MAXN];
            int ix = 0;
            for (Mask s = seen; s; s &= s - 1)
                m[low(s)] = ix++;
            Marks b;
            for (Mask s = seen; s; s &= s - 1) {
                int i = low(s);
                for (Mask z = a.g.r[i]; z; z &= z - 1)
                    b.g.r[m[i]] |= bit(m[low(z)]);
                for (Mask z = a.e.r[i]; z; z &= z - 1)
                    b.e.r[m[i]] |= bit(m[low(z)]);
            }
            if (!exceptional)
                c.g = Packed(canonical(b.g, k), k);
            else {
                Color t{b, k};
                t.refine({ones(k)}, 1);
                assert(t.done);
                c = t.best;
            }
        }
        int j = count++;
        while (j > 0 && (lens[j - 1] < k || (lens[j - 1] == k && c < parts[j - 1]))) {
            parts[j] = parts[j - 1];
            lens[j] = lens[j - 1];
            --j;
        }
        parts[j] = c;
        lens[j] = k;
    }
    if (count == 1)
        return parts[0];
    Marks res;
    int pos = 0;
    for (int j = 0; j < count; ++j) {
        auto b = parts[j].decode(lens[j]);
        for (int i = 0; i < lens[j]; ++i) {
            res.g.r[pos + i] = b.g.r[i] << pos;
            res.e.r[pos + i] = b.e.r[i] << pos;
        }
        pos += lens[j];
    }
    return {Packed(res.g, f), Packed(res.e, f)};
}
struct Set {
    struct Bucket {
        mutex mu;
        unordered_set<Enc, EncHash> data;
    };
    array<Bucket, 256> buckets;
    bool insert(const Enc &z) {
        auto &b = buckets[EncHash{}(z) >> 56];
        lock_guard<mutex> lk(b.mu);
        return b.data.insert(z).second;
    }
};
// A profile is a selection bitmap plus two unit corrections.
struct Ind {
    Mask u, plus, minus;
    int coord(int i) const { return int((u >> i) & 1) + int((plus >> i) & 1) - int((minus >> i) & 1); }
    i64 dot(const i64 *v) const {
        i64 t = 0;
        for (Mask z = u; z; z &= z - 1)
            t += v[low(z)];
        for (Mask z = plus; z; z &= z - 1)
            t += v[low(z)];
        for (Mask z = minus; z; z &= z - 1)
            t -= v[low(z)];
        return t;
    }
    bool exceptional() const { return plus || minus; }
};
struct Prefix {
    i64 d, last, offset, row[MAXN], budget;
    Divider div{1};
    Mask prev;
};
// Hilbert symbols on the codimension-two core and one-row extensions.
// The period classes are exact. Finite prime screening cannot establish
// rational equivalence, but a single failed prime proves impossibility.
struct LocalForms {
    static constexpr int np = 32;
    static constexpr int primes[np] = {2,  3,  5,  7,  11, 13, 17, 19, 23, 29,  31,  37,  41,  43,  47,  53,
                                       59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131};
    struct Info {
        u64 inv, lim;
        uint8_t chi[132];
    };
    inline static Info tab[np];
    static void init() {
        for (int k = 1; k < np; ++k) {
            int p = primes[k];
            auto &t = tab[k];
            t.inv = Divider(p).inv;
            t.lim = UINT64_MAX / p;
            fill(t.chi, t.chi + p, 1);
            for (int j = 1; j < p; ++j)
                t.chi[j * j % p] = 0;
        }
    }
    // Return 1 when the unit is a quadratic nonresidue; add 2
    // for an odd valuation. At two, store the odd unit mod 8.
    static int cl(int k, u64 a) {
        if (!k) {
            int v = countr_zero(a);
            return ((a >> v) & 7) | ((v & 1) << 3);
        }
        auto &t = tab[k];
        int b = 0;
        while (a * t.inv <= t.lim) {
            a *= t.inv;
            b ^= 2;
        }
        return b | t.chi[a % primes[k]];
    }
    static int hil(int k, int a, int b) {
        if (!k)
            return (((a >> 1) & (b >> 1)) ^ ((a >> 3) & ((b * b - 1) >> 3)) ^
                    ((b >> 3) & ((a * a - 1) >> 3))) &
                   1;
        return ((a & (b >> 1)) ^ (b & (a >> 1)) ^ ((a >> 1) & (b >> 1) & (primes[k] >> 1))) & 1;
    }
    static int neg(int k, int a) { return k ? a ^ ((primes[k] >> 1) & 1) : ((a & 8) | ((-a) & 7)); }
    uint8_t allow2[16];
    struct Odd {
        u64 inv, lim;
        int k;
        uint8_t allow[4];
    };
    Odd special[np];
    int special_n = 0;
    Odd inert[np];
    int inert_n = 0;
    bool possible = true;
    void prepare(int r, Prefix *p, i64 d) {
        for (int k = 0; k < np; ++k) {
            u64 q = primes[k];
            auto &z = tab[k];
            if (k && u64(d) * z.inv > z.lim) {
                if (z.chi[q - d % q])
                    inert[inert_n++] = {z.inv, z.lim, k, {}};
                continue;
            }
            int prev = k ? 0 : 1, h = 0;
            for (int i = 0; i < r; ++i) {
                int c = cl(k, p[i].d);
                h ^= hil(k, prev, neg(k, c));
                prev = c;
            }
            h ^= hil(k, prev, neg(k, k ? 0 : 1));
            if (!k) {
                bool any = false;
                for (int j = 1; j < 16; j += 2)
                    any |= (allow2[j] = hil(k, neg(k, prev), j) == h) != 0;
                possible &= any;
            } else {
                Odd &t = special[special_n++];
                t = {z.inv, z.lim, k, {}};
                bool any = false;
                for (int j = 0; j < 4; ++j)
                    any |= (t.allow[j] = hil(k, neg(k, prev), j) == h) != 0;
                if (t.allow[0] && t.allow[1] && t.allow[2] && t.allow[3])
                    --special_n;
                possible &= any;
            }
            if (!possible)
                break;
        }
    }
    bool pass(u64 e) const {
        if (!allow2[cl(0, e)])
            return false;
        for (int j = 0; j < special_n; ++j) {
            auto &t = special[j];
            if (!t.allow[cl(t.k, e)])
                return false;
        }
        for (int j = 0; j < inert_n; ++j) {
            auto &t = inert[j];
            u64 x = e * t.inv;
            if (x <= t.lim) {
                if (x * t.inv > t.lim)
                    return false;
                if (cl(t.k, e) & 2)
                    return false;
            }
        }
        return true;
    }
};

#include "rank_r2.hpp"
struct Greedy {
    Rank5 rank5;
    LocalForms forms;
    int r;
    Marks a;
    i64 K[MAXN][MAXN];
    Prefix p[MAXN];
    i64 d = 4, lower = 0;
    u64 calls = 0, above = 0, accepted = 0, exceptional = 0;
    i64 offsets[MAXN];
    int order[MAXN];
    // Only the processing order: put larger classes of true twins first.
    void permute() {
        int order[MAXN], key[MAXN];
        for (int i = 0; i < r; ++i) {
            int k = 0;
            for (int j = 0; j < r; ++j)
                k += a.twin(i, j);
            key[i] = 32 * k - popcount(a.g.r[i]);
            int j = i;
            while (j && key[order[j - 1]] < key[i]) {
                order[j] = order[j - 1];
                --j;
            }
            order[j] = i;
        }
        Marks b;
        int idx[MAXN];
        for (int j = 0; j < r; ++j)
            idx[order[j]] = j;
        for (int j = 0; j < r; ++j) {
            int i = order[j];
            for (Mask z = a.g.r[i]; z; z &= z - 1)
                b.g.r[j] |= bit(idx[low(z)]);
            for (Mask z = a.e.r[i]; z; z &= z - 1)
                b.e.r[j] |= bit(idx[low(z)]);
        }
        a = b;
    }
    void budget(i64 limit) {
        for (int i = 0; i < r; ++i)
            p[i].budget = checked(I(limit) * p[i].d / d);
    }
    void prepare() {
        permute();
        for (int i = 0; i < r; ++i) {
            Mask z = a.g.r[i] & ones(i), ex = a.e.r[i] & ones(i);
            Ind u{z, z & ex, ex & ~z};
            i64 v[MAXN];
            I u0 = I(n) * d;
            for (int j = 0; j < i; ++j) {
                I q = 0;
                for (int l = 0; l < i; ++l)
                    q -= K[j][l];
                assert(q % 4 == 0);
                q = q / 4 + u.dot(K[j]);
                v[j] = -checked(q);
                u0 += I(v[j]) * (4 * u.coord(j) - 1);
            }
            assert(u0 % 4 == 0 && u0 > 0);
            i64 e = checked(u0 / 4);
            Prefix &s = p[i];
            s.last = d;
            s.d = e;
            s.div = Divider(d);
            I q = -d;
            for (int j = 0; j < i; ++j) {
                for (int k = 0; k <= j; ++k)
                    K[k][j] = K[j][k] = s.div(I(e) * K[j][k] + I(v[j]) * v[k]);
                K[i][j] = K[j][i] = s.row[j] = v[j];
                q -= v[j];
            }
            K[i][i] = d;
            assert(q % 4 == 0);
            s.offset = checked(q / 4);
            s.prev = 0;
            for (int j = i - 1; j >= 0; --j)
                if (a.twin(i, j)) {
                    s.prev = bit(j);
                    break;
                }
            d = e;
        }
        int k = n - r;
        for (int i = 0; i < r; ++i) {
            I v = 0;
            for (int j = 0; j < r; ++j)
                v -= K[i][j];
            assert(v % 4 == 0);
            offsets[i] = checked(v / 4);
            order[i] = i;
        }
        sort(order, order + r, [&](int i, int j) { return K[i][i] > K[j][j]; });
        if (k > 2) {
            mpz_t power;
            mpz_init(power);
            mpz_ui_pow_ui(power, d, k - 1);
            mpz_mul_ui(power, power, T);
            mpz_root(power, power, k);
            assert(mpz_fits_slong_p(power));
            lower = mpz_get_si(power);
            mpz_clear(power);
            budget(lower);
        }
    }
    i64 zvec[MAXN], top = INT64_MAX;
    // For every substitution of an old index by the proposed new one,
    // the determinant must be no larger than d.
    bool maximal(Ind u, i64 e) {
        for (int j = 0; j < r; ++j) {
            int i = order[j];
            I q = I(d) * d - I(e) * K[i][i];
            if (q < 0)
                return false;
            i64 z = offsets[i] + u.dot(K[i]);
            if (I(z) * z > q)
                return false;
            zvec[i] = z;
        }
        return true;
    }
    // A bordered leading minor. e(t) = e(0)-2*t*z-t*t*last.
    // Current twin class entries are listed in weakly decreasing order.
    template <bool pooling = false, class F> void extend(int i, i64 e, Ind u, F &emit) {
        ++calls;
        const Prefix &s = p[i];
        i64 z = s.offset + u.dot(s.row);
        i64 e0 = s.div(I(s.d) * e - I(z) * z);
        auto test = [&](i64 t, Ind v) {
            if (t <= s.budget)
                return;
            if (i + 1 == rank5.stop && !rank5.pass(v))
                return;
            if (i + 1 < r)
                extend<pooling>(i + 1, t, v, emit);
            else {
                if constexpr (pooling) {
                    emit(v, t);
                    return;
                }
                ++above;
                if (t > top)
                    return;
                if (sieve && r == n - 2 && !forms.pass(t))
                    return;
                if (!maximal(v, t))
                    return;
                ++accepted;
                exceptional += v.exceptional();
                emit(v, t);
            }
        };
        if (!(s.prev & u.minus))
            test(e0, u);
        if (!s.prev || (s.prev & u.u))
            test(e0 - 2 * z - s.last, {u.u | bit(i), u.plus, u.minus});
        test(e0 + 2 * z - s.last, {u.u, u.plus, u.minus | bit(i)});
        if (!s.prev || (s.prev & u.plus))
            test(e0 - 4 * z - 4 * s.last, {u.u | bit(i), u.plus | bit(i), u.minus});
    }
};
struct Profile {
    i64 e, base;
    Ind u;
    i64 z[MAXN];
};
struct Work {
    u64 poolrows = 0, probes = 0;
    u64 calls = 0, above = 0, accepted = 0, pairs = 0, leaves = 0, exceptional = 0, signed_pairs = 0;
    vector<Enc> out;
    u64 cores = 0, marked = 0, core_calls = 0, core_above = 0, core_accepted = 0, core_exceptional = 0;
    vector<Profile> rows;
    vector<Square> squares;
};
// Every relative permutation of two sorted profiles in the parent's
// true-twin classes. Only entries in equal cells of the first profile
// may be re-sorted while that profile is fixed.
template <class F>
void permutations_of_second(const Ind &a, Ind b, const Mask *twins, int m, int l, F &emit) {
    for (; l < m; ++l) {
        Mask z = twins[l];
        int j = low(z);
        bool da = false, db = false;
        for (Mask f = z; f; f &= f - 1) {
            da |= a.coord(j) != a.coord(low(f));
            db |= b.coord(j) != b.coord(low(f));
        }
        if (!da || !db)
            continue;
        int bits[MAXN], vals[MAXN], cnt = 0;
        for (Mask f = z; f; f &= f - 1) {
            bits[cnt] = low(f);
            vals[cnt++] = b.coord(low(f));
        }
        do {
            Ind v{b.u & ~z, b.plus & ~z, b.minus & ~z};
            bool first = true;
            for (int i = 0; i < cnt; ++i) {
                if (i && vals[i] > vals[i - 1] && a.coord(bits[i]) == a.coord(bits[i - 1])) {
                    first = false;
                    break;
                }
                if (vals[i] > 0)
                    v.u |= bit(bits[i]);
                if (vals[i] == 2)
                    v.plus |= bit(bits[i]);
                if (vals[i] == -1)
                    v.minus |= bit(bits[i]);
            }
            if (first)
                permutations_of_second(a, v, twins, m, l + 1, emit);
        } while (prev_permutation(vals, vals + cnt));
        return;
    }
    emit(b);
}
struct PairSearch {
    Greedy &s;
    Work &w;
    Set &seen;
    Mask twins[MAXN]{};
    int m = 0;
    i64 Emax = 0;
    void add(Ind u, i64 e) {
        auto &a = w.rows.emplace_back();
        a.u = u;
        a.e = e;
        i64 v = -s.d;
        for (int i = 0; i < s.r; ++i) {
            a.z[i] = s.zvec[i];
            v += a.z[i];
        }
        assert(v % 4 == 0);
        a.base = v / 4;
        Emax = max(Emax, e);
    }
    void output(const Ind &u, const Ind &v, int edge, i64 k) {
        int r = s.r;
        Marks b = s.a;
        b.add(r, u.u, u.plus, u.minus);
        b.add(r + 1, v.u, v.plus, v.minus);
        b.edge(r, r + 1, edge);
        auto enc = forest(b, n);
        if (!seen.insert(enc))
            return;
        auto a = enc.decode(n);
        vector<int> changes;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j)
                if (a.e.r[i] & bit(j))
                    changes.push_back(i * n + j);
        w.squares.push_back({k, int(changes.size()), a.g, changes});
    }
    void emit(Mask u, Mask v, int edge, i64 k, int at, int to_move) {
        if (to_move) {
            for (int l = at; l < m; ++l) {
                Mask take = u & v & twins[l], give = twins[l] & ~(u | v);
                Mask y = v;
                for (int b = 1; b <= to_move && take && give; ++b) {
                    y ^= bit(low(take)) | bit(low(give));
                    take &= take - 1;
                    give &= give - 1;
                    emit(u, y, edge, k, l + 1, to_move - b);
                }
            }
            return;
        }
        output({u, 0, 0}, {v, 0, 0}, edge, k);
    }
    void signed_combos(const Profile &a, Ind b, I prod, const Divider &div) {
        i64 z = a.base - b.dot(a.z);
        for (int edge = -1; edge <= 2; ++edge) {
            i64 b0 = z + edge * s.d;
            I total = prod - I(b0) * b0;
            if (total <= I(T) * s.d)
                continue;
            ++w.leaves;
            if (auto k = check_square(div(total)))
                output(a.u, b, edge, k);
        }
    }
    void run() {
        if (sieve) {
            s.forms.prepare(s.r, s.p, s.d);
            if (!s.forms.possible)
                return;
        }
        w.rows.clear();
        Emax = 0;
        auto push = [&](Ind u, i64 e) { add(u, e); };
        // For a successful pair, the larger one-row determinant exceeds
        // sqrt(T*d); once its maximum is known we can bound the smaller.
        I goal = I(T) * s.d;
        i64 root = 1LL << 58;
        for (;;) {
            i64 next = (root + goal / root) / 2;
            if (next >= root)
                break;
            root = next;
        }
        assert(I(root) * root <= goal && I(root + 1) * (root + 1) > goal);
        s.budget(root);
        s.extend(0, n, {}, push);
        if (!Emax)
            return;
        s.top = root;
        s.budget(checked(goal / Emax));
        s.extend(0, n, {}, push);
        evaluate();
    }
    // The shared-profile method enters here with a superset of the
    // sufficient one-row list, in the same sorted-twin convention.
    void evaluate() {
        Mask un = ones(s.r);
        while (un) {
            int j = low(un);
            Mask t = bit(j);
            un ^= t;
            for (Mask y = un; y; y &= y - 1)
                if (s.a.twin(j, low(y)))
                    t |= bit(low(y));
            un &= ~t;
            if (!has_single_bit(t))
                twins[m++] = t;
        }
        if (m)
            assert(s.d % (h - 1) == 0);
        auto &v = w.rows;
        sort(v.begin(), v.end(), [](auto &a, auto &b) { return a.e > b.e; });
        Divider div(s.d);
        i64 step = s.d / (h - 1);
        for (size_t i = 0; i < v.size() && I(v[i].e) * v[i].e > I(T) * s.d; ++i) {
            auto &a = v[i];
            Mask split[MAXN];
            int k = 0;
            for (int x = 0; x < m; ++x)
                if ((a.u.u & twins[x]) && (~a.u.u & twins[x]))
                    split[k++] = twins[x];
            for (size_t j = i; j < v.size(); ++j) {
                auto &b = v[j];
                I prod = I(a.e) * b.e;
                if (prod <= I(T) * s.d)
                    break;
                ++w.pairs;
                if (a.u.exceptional() || b.u.exceptional()) {
                    ++w.signed_pairs;
                    auto consume = [&](Ind v) { signed_combos(a, v, prod, div); };
                    permutations_of_second(a.u, b.u, twins, m, 0, consume);
                    continue;
                }
                i64 z = a.base;
                for (Mask y = b.u.u; y; y &= y - 1)
                    z -= a.z[low(y)];
                // Redistributing b inside a split class changes the cross
                // term by d/(h-1) per lost intersection, for every class.
                int count = 0;
                for (int x = 0; x < k; ++x)
                    count += min(popcount(a.u.u & b.u.u & split[x]), popcount(~(a.u.u | b.u.u) & split[x]));
                for (int t = 0; t <= count; ++t, z += step) {
                    for (int edge = -1; edge <= 2; ++edge) {
                        i64 b0 = z + edge * s.d;
                        I total = prod - I(b0) * b0;
                        if (total <= I(T) * s.d)
                            continue;
                        i64 d = div(total);
                        ++w.leaves;
                        if (auto root = check_square(d))
                            emit(a.u.u, b.u.u, edge, root, 0, t);
                    }
                }
            }
        }
    }
};

#include "sharing_r2.hpp"
// A full global hash table is unnecessary at the largest core sizes.
// The last levels use exact per-parent deduplication and visit all ties.
// Counters at those levels count visits, not isomorphism classes.
void complete(const Enc &z, int r, Work &w, Set &seen, int allowed = 100) {
    Greedy s;
    s.r = r;
    s.a = z.decode(r);
    s.prepare();
    if (rank_test) {
        if (allowed == 100) {
            if (!s.rank5.prepare(s.a, r, s.d))
                return;
        } else {
            s.rank5.limit = allowed;
            s.rank5.get_pieces(s.a, r);
        }
    }
    if (r == n - 3 && shared_profiles) {
        Sharing sh{s, w, seen};
        sh.run();
        return;
    }
    if (r == n - 2) {
        ++w.cores;
        w.marked += !(z.e == Packed());
        PairSearch pair{s, w, seen};
        pair.run();
        w.calls += s.calls;
        w.above += s.above;
        w.accepted += s.accepted;
        w.exceptional += s.exceptional;
        return;
    }
    vector<pair<Enc, int>> children;
    auto save = [&](Ind u, i64 e) {
        Marks b = s.a;
        b.add(r, u.u, u.plus, u.minus);
        Rank5 g;
        if (rank_test && !g.prepare(b, r + 1, e))
            return;
        children.emplace_back(forest(b, r + 1), g.limit);
    };
    s.extend(0, n, {}, save);
    w.core_calls += s.calls;
    w.core_above += s.above;
    w.core_accepted += s.accepted;
    w.core_exceptional += s.exceptional;
    sort(children.begin(), children.end());
    children.erase(unique(children.begin(), children.end()), children.end());
    for (const auto &[c, q] : children)
        complete(c, r + 1, w, seen, q);
}

int main(int argc, char **argv) {
    assert(argc == 6);
    n = atoi(argv[1]);
    assert(n == 15 || n == 19 || n == 23);
    h = (n + 1) / 4;
    i64 cut = atoll(argv[2]);
    assert(cut >= (n == 15 ? 25515 : n == 19 ? 3411968 : 662671875) && cut < 800000000);
    assert(string(argv[4]) == "ge" || string(argv[4]) == "gt");
    T = cut * cut - (string(argv[4]) == "ge");
    threads = atoi(argv[3]);
    assert(threads > 0 && threads <= 8);
    string mode = argv[5];
    assert(mode == "sieve" || mode == "plain" || mode == "fast" || mode == "rank");
    shared_profiles = mode == "fast";
    rank_test = shared_profiles || mode == "rank";
    assert(!rank_test || n == 23);
    sieve = mode != "plain";
    LocalForms::init();
    for (i64 i = 0; i < SMOD; ++i)
        sqtab[(i * i) % SMOD] = true;
    const int split = n - 4;
    vector<Enc> list{Enc{}};
    for (int r = 1; r < split; ++r) {
        Set seen;
        vector<Work> workers(threads);
        parallel_for(
            list.size(),
            [&](size_t k, int id) {
                Greedy s;
                s.r = r;
                s.a = list[k].decode(r);
                s.prepare();
                auto &w = workers[id];
                auto emit = [&](Ind u, i64) {
                    Marks b = s.a;
                    b.add(r, u.u, u.plus, u.minus);
                    Enc z = forest(b, r + 1);
                    if (seen.insert(z))
                        w.out.push_back(z);
                };
                s.extend(0, n, {}, emit);
                w.calls += s.calls;
                w.above += s.above;
                w.accepted += s.accepted;
            },
            16);
        vector<Enc> dest;
        u64 calls = 0, above = 0, accepted = 0, count = 0;
        for (auto &v : workers)
            count += v.out.size();
        dest.reserve(count);
        for (auto &v : workers) {
            calls += v.calls;
            above += v.above;
            accepted += v.accepted;
            dest.insert(dest.end(), v.out.begin(), v.out.end());
        }
        u64 marked = 0;
        for (auto &z : dest)
            if (!(z.e == Packed()))
                ++marked;
        cout << "ROW " << r + 1 << " " << calls << " " << above << " " << accepted << " " << count << " "
             << marked << " " << elapsed() << endl;
        list = move(dest);
    }
    vector<Work> workers(threads);
    Set seen;
    const size_t batch = max(size_t(20000), list.size() / 50);
    for (size_t first = 0; first < list.size(); first += batch) {
        size_t count = min(batch, list.size() - first);
        parallel_for(
            count, [&](size_t k, int id) { complete(list[first + k], split, workers[id], seen); }, 1);
        if (list.size() > batch) {
            u64 cores = 0, pairs = 0, squares = 0;
            for (auto &w : workers) {
                cores += w.cores;
                pairs += w.pairs;
                squares += w.squares.size();
            }
            cout << "PROGRESS " << first + count << " " << list.size() << " " << cores << " " << pairs << " "
                 << squares << " " << elapsed() << endl;
        }
    }
    vector<Square> all;
    Work sums;
    for (auto &v : workers) {
        sums.calls += v.calls;
        sums.above += v.above;
        sums.accepted += v.accepted;
        sums.core_calls += v.core_calls;
        sums.core_above += v.core_above;
        sums.core_accepted += v.core_accepted;
        sums.core_exceptional += v.core_exceptional;
        sums.exceptional += v.exceptional;
        sums.signed_pairs += v.signed_pairs;
        sums.poolrows += v.poolrows;
        sums.probes += v.probes;
        sums.pairs += v.pairs;
        sums.leaves += v.leaves;
        sums.cores += v.cores;
        sums.marked += v.marked;
        all.insert(all.end(), v.squares.begin(), v.squares.end());
    }
    if (shared_profiles)
        cout << "POOL " << sums.poolrows << " " << sums.probes << endl;
    cout << "CORES " << sums.core_calls << " " << sums.core_above << " " << sums.core_accepted << " "
         << sums.core_exceptional << " " << sums.cores << " " << sums.marked << endl;
    cout << "PROFILES " << sums.calls << " " << sums.above << " " << sums.accepted << " " << sums.exceptional
         << endl;
    cout << "PAIRS " << sums.pairs << " " << sums.signed_pairs << " " << sums.leaves << " " << all.size()
         << endl;
    sort(all.begin(), all.end(), [](const auto &a, const auto &b) {
        return tie(a.depth, a.k, a.g, a.changes) < tie(b.depth, b.k, b.g, b.changes);
    });
    for (auto &s : all) {
        cout << "S " << s.k << " " << s.depth;
        for (int j = 0; j < n; ++j)
            cout << " " << s.g.r[j];
        for (int m : s.changes)
            cout << " " << m;
        cout << "\n";
    }
    cout << "END " << elapsed() << endl;
    return 0;
}
