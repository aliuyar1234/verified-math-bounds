#pragma once
// Shared exact arithmetic, graph encodings, and thread limit.
// Both executables are built as separate single translation units.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <map>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled
#endif

using namespace std;
using i64 = int64_t;
using u64 = uint64_t;
using I = __int128;
using U = unsigned __int128;
using Mask = uint32_t;
constexpr int MAXN = 23;
int n, h, threads;
i64 T;
using Clock = chrono::steady_clock;
auto start_time = Clock::now();
i64 elapsed() {
    return chrono::duration_cast<chrono::milliseconds>(Clock::now() - start_time).count();
}
Mask bit(int i) {
    return Mask(1) << i;
}
Mask ones(int i) {
    return bit(i) - 1;
}
int low(Mask x) {
    return countr_zero(x);
}
template <class F> void parallel_for(size_t count, F func, size_t step = 32) {
    atomic<size_t> next(0);
    vector<thread> workers;
    auto work = [&](int id) {
        while (true) {
            size_t i = next.fetch_add(step, memory_order_relaxed);
            if (i >= count)
                break;
            size_t end = min(count, i + step);
            for (; i < end; ++i)
                func(i, id);
        }
    };
    for (int i = 1; i < threads && i * step < count; ++i)
        workers.emplace_back(work, i);
    work(0);
    for (auto &t : workers)
        t.join();
}
i64 checked(I x) {
    assert(x >= numeric_limits<i64>::min() && x <= numeric_limits<i64>::max());
    return (i64)x;
}
// Exact division of a known multiple with quotient fitting in int64_t.
// Peel off the power of two, invert the odd part modulo 2^64.
struct Divider {
    u64 inv;
    int shift;
    i64 denominator;
    explicit Divider(i64 d) {
        assert(d > 0);
        denominator = d;
        shift = countr_zero((u64)d);
        u64 a = (u64)d >> shift;
        inv = a; // a*a=1 (mod 8)
        for (int k = 0; k < 5; ++k)
            inv *= 2 - a * inv;
    }
    i64 operator()(I x) const {
        i64 q = bit_cast<i64>(u64(U(x) >> shift) * inv);
        assert(I(q) * denominator == x);
        return q;
    }
};
struct Graph {
    Mask r[MAXN]{};
    bool operator==(const Graph &a) const { return memcmp(r, a.r, sizeof r) == 0; }
    bool operator<(const Graph &a) const { return lexicographical_compare(r, r + MAXN, a.r, a.r + MAXN); }
};
u64 mix64(u64 x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
// Four words for all 253 unordered pairs. f is known from the bucket.
struct Packed {
    u64 a[4]{};
    Packed() = default;
    Packed(const Graph &g, int f) {
        for (int i = 1, j = 0; i < f; j += i, ++i) {
            u64 z = g.r[i] & ones(i);
            int k = j >> 6, b = j & 63;
            a[k] |= z << b;
            if (b + i > 64)
                a[k + 1] |= z >> (64 - b);
        }
    }
    Graph unpack(int f) const {
        Graph g;
        g.r[0] = 1;
        for (int i = 1, j = 0; i < f; j += i, ++i) {
            int k = j >> 6, b = j & 63;
            u64 z = a[k] >> b;
            if (b + i > 64)
                z |= a[k + 1] << (64 - b);
            Mask v = z & ones(i);
            g.r[i] = v | bit(i);
            for (; v; v &= v - 1)
                g.r[low(v)] |= bit(i);
        }
        return g;
    }
    bool operator==(const Packed &y) const = default;
    bool operator<(const Packed &y) const { return lexicographical_compare(a, a + 4, y.a, y.a + 4); }
    u64 hash() const {
        return mix64(a[0] + a[1] * 0xbf58476d1ce4e5b9ULL + a[2] * 0x94d049bb133111ebULL + a[3] * 1000000007);
    }
};
// Exact ordered partition refinement. Each new colour describes the old
// colour and a mixed-radix encoding of neighbour counts in its cells.
struct Canon {
    const Graph &g;
    int f;
    Graph result{};
    bool done = false;
    struct State {
        int count;
        Mask cell[MAXN];
    };
    void refine(State &s) {
        Mask sig[MAXN], wt[MAXN];
        while (s.count < f) {
            Mask a = 1;
            for (int j = 0; j < s.count; ++j) {
                for (Mask z = s.cell[j]; z; z &= z - 1)
                    wt[low(z)] = a;
                a *= popcount(s.cell[j]) + 1;
            }
            State t{0, {}};
            for (int j = 0; j < s.count; ++j) {
                Mask set = s.cell[j];
                if (has_single_bit(set)) {
                    t.cell[t.count++] = set;
                    continue;
                }
                int lo = t.count;
                for (Mask z = set; z; z &= z - 1) {
                    int i = low(z);
                    Mask key = 0;
                    for (Mask x = g.r[i]; x; x &= x - 1)
                        key += wt[low(x)];
                    int k = lo;
                    while (k < t.count && sig[k] > key)
                        ++k;
                    if (k < t.count && sig[k] == key) {
                        t.cell[k] |= bit(i);
                        continue;
                    }
                    for (int l = t.count; l > k; --l) {
                        sig[l] = sig[l - 1];
                        t.cell[l] = t.cell[l - 1];
                    }
                    sig[k] = key;
                    t.cell[k] = bit(i);
                    ++t.count;
                }
            }
            if (t.count == s.count)
                break;
            s = t;
        }
        int order[MAXN], k = 0;
        Mask b[MAXN];
        for (int j = 0; j < s.count; ++j) {
            Mask z = s.cell[j];
            if (!has_single_bit(z)) {
                int i = low(z);
                bool closed = true, open = true;
                for (Mask x = z & (z - 1); x; x &= x - 1) {
                    int y = low(x);
                    closed &= (g.r[y] == g.r[i]);
                    open &= ((g.r[y] ^ bit(y)) == (g.r[i] ^ bit(i)));
                }
                if (!closed && !open) {
                    for (Mask x = z; x; x &= x - 1) {
                        int y = low(x);
                        bool dup = false;
                        for (Mask u = z & ones(y); u; u &= u - 1) {
                            int l = low(u);
                            if (g.r[l] == g.r[y] || (g.r[l] ^ bit(l)) == (g.r[y] ^ bit(y))) {
                                dup = true;
                                break;
                            }
                        }
                        if (dup)
                            continue;
                        State t = s;
                        for (int l = s.count; l > j + 1; --l)
                            t.cell[l] = s.cell[l - 1];
                        ++t.count;
                        t.cell[j] = bit(y);
                        t.cell[j + 1] = z ^ bit(y);
                        refine(t);
                    }
                    return;
                }
            }
            for (; z; z &= z - 1) {
                int i = low(z);
                order[k] = i;
                b[i] = bit(k++);
            }
        }
        Graph candidate;
        for (int j = 0; j < f; ++j) {
            Mask v = 0;
            for (Mask x = g.r[order[j]]; x; x &= x - 1)
                v |= b[low(x)];
            candidate.r[j] = v;
        }
        if (!done || candidate < result)
            result = candidate;
        done = true;
    }
    Graph operator()() {
        State s{1, {ones(f)}};
        refine(s);
        assert(done);
        return result;
    }
};
Graph canonical(const Graph &g, int f) {
    return Canon{g, f}();
}
constexpr int SMOD = 64 * 9 * 5 * 7;
bool sqtab[SMOD];
i64 check_square(i64 d) {
    assert(d > 0);
    if (!sqtab[d % SMOD])
        return 0;
    u64 v = d;
    u64 t = u64(1) << ((bit_width(v) + 1) / 2);
    while (true) {
        u64 r = (t + v / t) / 2;
        if (r >= t)
            return t * t == v ? t : 0;
        t = r;
    }
}
struct Square {
    i64 k;
    int depth;
    Graph g;
    vector<int> changes;
};
