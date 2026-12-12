// Track 179. Exact reverse cloning and multiset search. See R2_REPORT.md.
// Compile with clang++ -O3 -std=c++20 -pthread search_r2.cpp -o search_r2
#include "core_r2.hpp"

constexpr u64 ONE = 1ULL << 30;
i64 powers[MAXN + 1], U1, U2, U0, parent_min;
bool baseline;
struct MW {
    i64 m = 1, w = 0;
};
MW join(MW x, MW y) {
    return {checked(I(x.m) * y.m), checked(I(x.m) * y.w + I(x.w) * y.m)};
}
i64 D(MW x) {
    return 4 * x.m - x.w;
}
struct Pad {
    i64 m, d;
};
struct Partition {
    vector<int> p;
    MW a;
};
vector<Partition> parts[MAXN + 1];
vector<Pad> pads[MAXN + 1];
MW clique_data(int r) {
    return {powers[r - 1] * (h - 1 + r), powers[r - 1] * r};
}
void gen_parts(int rem, vector<int> &p, MW a, int total) {
    if (!rem) {
        parts[total].push_back({p, a});
        return;
    }
    for (int j = min(rem, p.empty() ? rem : p.back()); j >= 1; --j) {
        p.push_back(j);
        gen_parts(rem - j, p, join(a, clique_data(j)), total);
        p.pop_back();
    }
}
i64 best(MW a, int rem) {
    i64 mx = 0;
    for (Pad b : pads[rem])
        mx = max(mx, checked(I(a.m) * b.d - I(a.w) * b.m));
    return mx;
}
void make_pads() {
    powers[0] = 1;
    for (int i = 1; i <= n; ++i)
        powers[i] = powers[i - 1] * (h - 1);
    for (int i = 0; i <= n; ++i) {
        vector<int> pp;
        gen_parts(i, pp, {}, i);
        map<i64, i64> top;
        for (auto &p : parts[i])
            top[p.a.m] = max(top[p.a.m], D(p.a));
        auto &v = pads[i];
        for (auto [m, d] : top) {
            while (v.size() >= 2) {
                auto a = v[v.size() - 2], b = v.back();
                if (I(d - b.d) * (b.m - a.m) < I(b.d - a.d) * (m - b.m))
                    break;
                v.pop_back();
            }
            v.push_back({m, d});
        }
        // Certify domination of every omitted point by a vertical or chord.
        for (auto &p : parts[i]) {
            i64 x = p.a.m, y = D(p.a);
            auto it = lower_bound(v.begin(), v.end(), x, [](Pad a, i64 b) { return a.m < b; });
            assert(it != v.end());
            if (it->m == x)
                assert(it->d >= y);
            else {
                assert(it != v.begin());
                auto a = *(it - 1), b = *it;
                assert(I(a.d) * (b.m - x) + I(b.d) * (x - a.m) >= I(y) * (b.m - a.m));
            }
        }
        sort(v.begin(), v.end(), [](Pad a, Pad b) { return I(a.d) * b.m > I(b.d) * a.m; });
    }
    U1 = best({}, n - 1);
    U2 = best({}, n - 2);
    U0 = best({}, n);
    cout << "MAX " << U2 << " " << U1 << " " << U0 << endl;
}

Graph erase(const Graph &g, int f, int j) {
    Graph a;
    int k = 0;
    for (int i = 0; i < f; ++i)
        if (i != j)
            a.r[k++] = (g.r[i] & ones(j)) | ((g.r[i] >> (j + 1)) << j);
    return canonical(a, f - 1);
}
Graph append(const Graph &g, int r, const vector<int> &p, Mask u) {
    Graph a;
    int k = r + 1;
    a.r[r] = u | bit(r);
    for (int i = 0; i < r; ++i)
        a.r[i] = g.r[i] | (((u >> i) & 1) << r);
    for (int x : p) {
        Mask m = ones(x) << k;
        a.r[r] |= m;
        for (int j = 0; j < x; ++j)
            a.r[k++] = m | bit(r);
    }
    return canonical(a, k);
}
struct Component {
    Packed g;
    MW a;
    u64 score;
};
vector<Component> comps[MAXN + 1];

// Only needed when rule 3 cannot be used on two adjacent non-cut
// vertices. The extra vertex can make at most one non-cut vertex of H
// a cut, and then only by selecting that vertex alone.
Mask noncuts(const Graph &g, int r) {
    Mask res = 0;
    for (int i = 0; i < r; ++i) {
        Mask need = ones(r) ^ bit(i);
        Mask seen = 0, todo = need & -need;
        while (todo) {
            seen |= todo;
            Mask reach = 0;
            for (; todo; todo &= todo - 1)
                reach |= g.r[low(todo)];
            todo = reach & need & ~seen;
        }
        if (seen == need)
            res |= bit(i);
    }
    return res;
}
Mask pendant_options(const Graph &g, int r) {
    Mask non = noncuts(g, r), allowed = ones(r);
    for (Mask z = non; z; z &= z - 1) {
        int i = low(z);
        for (Mask y = g.r[i] & non & ones(i); y; y &= y - 1) {
            int j = low(y);
            if (g.r[i] != g.r[j]) {
                allowed &= bit(i) | bit(j);
                if (!allowed)
                    return 0;
            }
        }
    }
    return allowed;
}
vector<size_t> roots[MAXN + 1];

// Forward fraction-free elimination with preceding columns storing
// coefficients of earlier right hand side entries.
struct Row {
    i64 a[MAXN], e, z, w;
    Divider div{1};
    Mask prev;
};
MW trace(const Graph &g, int r, Row *table) {
    i64 d = 1, w = 0;
    for (int i = 0; i < r; ++i)
        for (int j = 0; j < r; ++j)
            table[i].a[j] = i == j ? h : int((g.r[i] >> j) & 1);
    for (int i = 0; i < r; ++i) {
        Row &row = table[i];
        row.prev = 0;
        for (int j = i - 1; j >= 0; --j)
            if (g.r[i] == g.r[j]) {
                row.prev = bit(j);
                break;
            }
        i64 e = row.e = row.a[i];
        assert(e > 0);
        i64 z = row.z = accumulate(row.a, row.a + i, d);
        Divider div(d);
        row.div = div;
        row.w = w = div(I(e) * w + I(z) * z);
        for (int j = i + 1; j < r; ++j) {
            auto a = table[j].a;
            i64 t = a[i];
            for (int k = 0; k < i; ++k)
                a[k] = div(I(e) * a[k] - I(t) * row.a[k]);
            for (int k = i + 1; k <= j; ++k)
                a[k] = div(I(e) * a[k] - I(t) * table[k].a[i]);
        }
        for (int j = i + 1; j < r; ++j)
            table[j].a[i] = -table[j].a[i];
        d = e;
    }
    assert(w > 0 && w < 4 * d);
    return {d, w};
}

constexpr int MAXE = MAXN * (MAXN - 1) / 2;
struct Choice {
    i64 m, d, lower;
    array<i64, MAXE + 1> by_edges{};
};
// Restrict the dual quadratic form to vectors constant on the selected
// vertices and on their complement. No assumptions on the graph except
// its size, number of edges, and connectivity. All bounds round outwards.
void screen(Choice &c, int r, MW a) {
    constexpr i64 scale = i64(1) << 30;
    i64 v = I(a.w) * scale / a.m;
    i64 d = (I(c.d) * scale + c.m - 1) / c.m;
    for (int e = r - 1; e <= r * (r - 1) / 2; ++e) {
        i64 lo = h * scale;
        for (int k = 1; k <= r; ++k) {
            if (v + k * scale / (h + k - 1) >= lo)
                break;
            int l = r - k;
            int p = h * k + min(k * (k - 1), 2 * e - 2 * (l != 0));
            int q = l ? h * l + min(l * (l - 1), 2 * e - 2) : 1;
            i64 alpha = scale * k * k / p, beta = scale * l * l / q;
            i64 gamma = scale * k * l / (p * q);
            i64 A = v + alpha, B = scale - v - alpha + gamma, C = d - v - alpha - beta + 2 * gamma;
            i64 gain = max(i64(0), 2 * B - C);
            if (B > 0 && B < C)
                gain = max(gain, checked(I(B) * B / C));
            lo = min(lo, A + gain);
        }
        I budget = I(h) * scale - lo;
        c.by_edges[e] =
            (budget <= 0 || budget * U1 <= I(T) * scale) ? U1 : max(c.lower, checked(I(T) * scale / budget));
    }
}
struct Plan {
    int r, f;
    const Partition *p;
    vector<Choice> options;
};
// Prefix budget. The 1/h is forced by a nonempty selection in H.
// We never assume the cost is below 1.
Plan make_plan(int r, int f, const Partition &p) {
    Plan out{r, f, &p, {}};
    I a = p.a.m, b = p.a.w;
    I v = h * a, z = a + h * b;
    if ((h * v - z) * U1 <= v * T)
        return out;
    for (auto [m, d] : pads[n - f]) {
        I k = d * v - z * m;
        if (k <= 0)
            continue;
        I c = (h * v - z) * k - (v - z) * (v - z) * m;
        if (c <= 0)
            continue;
        // E is integral. First cancel a factor to avoid a triple product.
        // For r>=1 the following numerator can exceed 128 bits. The two
        // factors simplify by v because k = v*d - z*m.
        assert(c % v == 0);
        I den = c / v;
        i64 lower = checked((k * T) / den);
        if (lower < U1) {
            Choice test{m, d, lower};
            if (!p.p.empty())
                screen(test, r, p.a);
            out.options.push_back(test);
        }
    }
    return out;
}
struct Shard {
    mutex mu;
    vector<uint32_t> index;
    vector<Packed> keys;
    bool insert(const Packed &g, u64 hash) {
        lock_guard<mutex> lk(mu);
        if (10 * keys.size() >= 7 * index.size()) {
            index.assign(max(size_t(8), index.size() * 2), 0);
            size_t mask = index.size() - 1;
            for (size_t i = 0; i < keys.size(); ++i) {
                size_t k = keys[i].hash() & mask;
                while (index[k])
                    k = (k + 1) & mask;
                index[k] = i + 1;
            }
        }
        size_t mask = index.size() - 1, k = hash & mask;
        while (index[k]) {
            if (keys[index[k] - 1] == g)
                return false;
            k = (k + 1) & mask;
        }
        keys.push_back(g);
        assert(keys.size() <= UINT32_MAX);
        index[k] = keys.size();
        return true;
    }
};
struct Graphs {
    static constexpr int shards = 256;
    array<Shard, shards> bucket;
    bool insert(const Packed &g) {
        u64 h = g.hash();
        return bucket[h >> 56].insert(g, h);
    }
    size_t size() const {
        size_t k = 0;
        for (auto &b : bucket)
            k += b.keys.size();
        return k;
    }
};
struct Local {
    vector<Component> additions;
    i64 accepted = 0, calls = 0, nodes = 0;
};
struct Trial {
    i64 x, d, E;
};
struct Limit {
    i64 k, lo, hi, maxq;
};
struct Grow {
    Graphs &out;
    Local &loc;
    const Graph &g;
    const Plan &plan;
    int r;
    Row table[MAXN];
    Grow(Graphs &all, Local &v, const Graph &y, const Plan &p, int f)
        : out(all), loc(v), g(y), plan(p), r(f) {}
    Trial choices[MAXN + 1];
    Limit limits[MAXN];
    MW a, total;
    int count = 0;
    Mask only = 0;
    i64 E = 0, x = 0;
    Mask non = 0;
    bool possible(Mask u) const {
        if (!non || has_single_bit(u))
            return true;
        // Higher difference, higher sum, then higher maximum degree.
        auto rank = [](Mask a, Mask b) {
            if (a == b)
                return 0;
            int x = popcount(a), y = popcount(b);
            return popcount(a ^ b) * 2048 + (x + y) * 32 + max(x, y);
        };
        int allowed = 0;
        for (Mask z = u; z; z &= z - 1)
            allowed = max(allowed, rank(u | bit(r), g.r[low(z)] | bit(r)));
        for (Mask z = non; z; z &= z - 1) {
            int i = low(z);
            Mask a = g.r[i] | (((u >> i) & 1) << r);
            for (Mask w = g.r[i] & non & ones(i); w; w &= w - 1) {
                int j = low(w);
                Mask b = g.r[j] | (((u >> j) & 1) << r);
                if (rank(a, b) > allowed)
                    return false;
            }
        }
        return true;
    }
    void leaf(i64 q, i64 c, Mask u) {
        if (!u)
            return;
        i64 t = checked(I(h) * total.m - I(a.m) * q - I(total.m / a.m) * a.w);
        i64 v = checked(I(total.m) - I(a.m) * c - I(total.m / a.m) * a.w);
        for (int i = 0; i < count; ++i) {
            auto [xx, dd, ee] = choices[i];
            if (I(ee) * t - I(xx) * v * v > I(total.m) * T) {
                if (!possible(u))
                    return;
                ++loc.accepted;
                Packed y(append(g, r, plan.p->p, u), plan.f);
                if (out.insert(y)) {
                    I w = I(total.w) * t + I(v) * v;
                    assert(w % total.m == 0);
                    MW b{t, checked(w / total.m)};
                    assert(b.m > 0 && b.w > 0 && b.w < 4 * b.m);
                    loc.additions.push_back({y, b, 0});
                }
                return;
            }
        }
    }
    void walk(int i, i64 d, i64 q, i64 c, Mask u) {
        ++loc.nodes;
        auto &row = table[i];
        i64 v = 0;
        for (Mask z = u; z; z &= z - 1)
            v += row.a[low(z)];
        auto div = row.div;
        i64 q0 = div(I(row.e) * q + I(v) * v);
        i64 c0 = div(I(row.e) * c + I(v) * row.z);
        auto check = [&](i64 qi, i64 ci, Mask w) {
            auto &b = limits[i];
            if (qi >= b.maxq)
                return;
            if (i + 1 == r) {
                leaf(qi, ci, w);
                return;
            }
            i64 delta = max({i64(0), b.lo - ci, ci - b.hi});
            if (I(b.maxq - qi) * b.k > I(delta) * delta)
                walk(i + 1, row.e, qi, ci, w);
        };
        check(q0, c0, u);
        if ((!only || (!u && (only & bit(i)))) && (!row.prev || (u & row.prev)))
            check(q0 + 2 * v + d, c0 + row.z, u | bit(i));
    }
    void run(MW data, bool known, Mask restriction = 0, int edges = 0) {
        if (restriction != ones(r))
            only = restriction;
        a = plan.p->a;
        if (!known) {
            data = trace(g, r, table);
            non = noncuts(g, r);
        }
        total = join(data, a);
        for (auto &choice : plan.options) {
            auto xx = choice.m, dd = choice.d;
            auto lo = known ? choice.by_edges[edges] : choice.lower;
            i64 ee = checked(I(total.m) * dd - I(total.w) * xx);
            if (ee > lo) {
                E = max(E, ee);
                choices[count++] = {xx, dd, ee};
            }
        }
        if (!count)
            return;
        ++loc.calls;
        if (known) {
            auto z = trace(g, r, table);
            assert(z.m == data.m && z.w == data.w);
        }
        x = choices[0].x;
        i64 d = choices[0].d;
        // Round the budget and denominator upwards. Enclose the
        // centre of the square in [lo,hi]. Exact leaf test below.
        constexpr i64 scale = i64(1) << 44;
        i64 z = I(a.w) * scale / a.m;
        i64 bud = h * scale - I(T) * scale / E - z;
        i64 den = I(d) * scale / x + 1 - z;
        assert(bud >= 0);
        for (int i = 0; i < r; ++i) {
            auto &row = table[i];
            i64 k = (I(den) * row.e >> 44) + 1 - row.w;
            assert(k > 0);
            i64 lo = (I(scale - z - 1) * row.e) >> 44;
            i64 hi = (I(scale - z) * row.e >> 44) + 1;
            i64 bound = (I(bud) * row.e >> 44) + 1;
            limits[i] = {k, lo, hi, bound};
        }
        walk(0, 1, 0, 0, 0);
    }
};
void catalogue(int f) {
    vector<Local> loc(threads);
    Graphs all, seen;
    auto &C = comps[f];
    MW a = clique_data(f);
    if (best(a, n - f) > T) {
        Graph g;
        fill(g.r, g.r + f, ones(f));
        Packed y(g, f);
        C.push_back({y, a, 0});
        all.insert(y);
    }
    vector<Plan> plans[MAXN + 1];
    struct Job {
        int r;
        size_t lo;
    };
    vector<Job> jobs;
    for (int r = 1; r <= f - 2; ++r)
        if (!comps[r].empty()) {
            for (auto &p : parts[f - r - 1]) {
                auto q = make_plan(r, f, p);
                if (!q.options.empty())
                    plans[r].push_back(move(q));
            }
            if (!plans[r].empty())
                for (size_t j = 0; j < roots[r].size(); j += 32)
                    jobs.push_back({r, j});
        }
    parallel_for(
        jobs.size(),
        [&](size_t k, int id) {
            auto [r, l] = jobs[k];
            for (size_t j = l; j < min(l + 32, roots[r].size()); ++j) {
                auto &x = comps[r][roots[r][j]];
                int ne = 0;
                for (u64 z : x.g.a)
                    ne += popcount(z);
                Graph g = x.g.unpack(r);
                for (auto &p : plans[r]) {
                    Grow work{all, loc[id], g, p, r};
                    work.run(x.a, true, x.score, ne);
                }
            }
        },
        1);
    auto collect = [&]() {
        size_t want = C.size();
        for (auto &v : loc)
            want += v.additions.size();
        if (want > C.capacity())
            C.reserve(max(want, C.size() + C.size() / 3));
        for (auto &v : loc) {
            C.insert(C.end(), v.additions.begin(), v.additions.end());
            v.additions.clear();
        }
    };
    collect();
    if (f >= 2) {
        auto p = make_plan(f - 1, f, parts[0][0]);
        for (size_t first = 0; first < C.size();) {
            size_t end = C.size();
            parallel_for(end - first, [&](size_t k, int id) {
                Graph g = C[first + k].g.unpack(f);
                for (int i = 0; i < f; ++i) {
                    if (find(g.r, g.r + i, g.r[i]) != g.r + i)
                        continue;
                    if (find(g.r + i + 1, g.r + f, g.r[i]) == g.r + f)
                        continue;
                    Graph y = erase(g, f, i);
                    if (!seen.insert(Packed(y, f - 1)))
                        continue;
                    Grow work{all, loc[id], y, p, f - 1};
                    work.run({}, false);
                }
            });
            first = end;
            collect();
        }
    }
    i64 total = 0, calls = 0, nodes = 0;
    for (auto &v : loc) {
        total += v.accepted;
        calls += v.calls;
        nodes += v.nodes;
    }
    assert(all.size() == C.size());
    if (f + 2 <= n) {
        parallel_for(
            C.size(), [&](size_t k, int) { C[k].score = pendant_options(C[k].g.unpack(f), f); }, 256);
        for (size_t k = 0; k < C.size(); ++k)
            if (C[k].score)
                roots[f].push_back(k);
    }
    cout << "ROOT " << f << " " << roots[f].size() << "\n";
    cout << "C " << f << " " << C.size() << " " << seen.size() << " " << total << " " << calls << " " << nodes
         << " " << elapsed() << endl;
    C.shrink_to_fit();
    if (f <= 6)
        for (auto &v : C) {
            cout << "SM " << f << " " << v.a.m << " " << v.a.w;
            auto g = v.g.unpack(f);
            for (int i = 0; i < f; ++i)
                cout << " " << g.r[i];
            cout << "\n";
        }
}
void unions();
void test_parents();
int main(int argc, char **argv) {
    assert(argc >= 4);
    n = atoi(argv[1]);
    h = (n + 1) / 4;
    assert(n == 15 || n == 19 || n == 23);
    i64 cut = atoll(argv[2]);
    assert(0 < cut && cut < 800000000);
    T = cut * cut - (argc >= 5 && string(argv[4]) == "ge");
    threads = atoi(argv[3]);
    assert(threads > 0 && threads <= 8);
    baseline = n == 23 && T == 690000000LL * 690000000;
    make_pads();
    assert(T < U0 && I(T) * 16 > I((n - 3) * (n - 3) - 4) * U2);
    if (argc == 6) {
        assert(string(argv[5]) == "parents" && n == 23 && T == 670000000LL * 670000000);
        test_parents();
        return 0;
    }
    for (int f = 1; f <= n; ++f)
        catalogue(f);
    unions();
}

// Upper score from exp(x) >= (1+x/64)^64, repeated downward
// rounding in the denominator, then upward rounding of the quotient.
i64 diagpow[MAXN + 1];
u64 quality(int f, const MW &a) {
    I num = I(a.w) * 72 * n - I(187) * f * a.m;
    I den = I(101) * n * a.m;
    I t = 64 * den + num;
    assert(t > 0);
    U b = U(t) * ONE / U(64 * den);
    for (int i = 0; i < 6; ++i)
        b = (b * b) / ONE;
    assert(b > 0 && b < 64 * ONE);
    U div = U(diagpow[f]) * b;
    return (U(ONE) * ONE * a.m + div - 1) / div;
}
u64 mul_up(u64 a, u64 b) {
    U v = (U(a) * b + ONE - 1) / ONE;
    assert(v <= (U(1) << 56));
    return u64(v);
}
u64 score_limit;
struct Full {
    int m[MAXN][MAXN]; // B=(G+J)/4
    i64 adj[MAXN][MAXN], z[MAXN];
    // Border one coordinate at a time. This is recomputed for each
    // exceptional parent, with symmetric rank-two tests for its children.
    void inverse(i64 d) {
        i64 old = 1;
        for (int i = 0; i < n; ++i) {
            i64 v[MAXN];
            I next = I(h) * old;
            for (int j = 0; j < i; ++j) {
                i64 t = 0;
                for (int l = 0; l < i; ++l)
                    if (m[i][l])
                        t -= m[i][l] * adj[l][j];
                v[j] = t;
                next += I(m[i][j]) * t;
            }
            i64 e = checked(next);
            assert(e > 0);
            Divider div(old);
            for (int j = 0; j < i; ++j) {
                for (int l = 0; l <= j; ++l)
                    adj[j][l] = adj[l][j] = div(I(e) * adj[j][l] + I(v[j]) * v[l]);
                adj[i][j] = adj[j][i] = v[j];
            }
            adj[i][i] = old;
            old = e;
        }
        I w = 0;
        for (int i = 0; i < n; ++i) {
            I q = 0;
            for (int j = 0; j < n; ++j)
                q += adj[i][j];
            w += (z[i] = checked(q));
        }
        assert(4 * old - w == d);
        Divider div(old);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j <= i; ++j)
                adj[i][j] = div(I(d) * adj[i][j] + I(z[i]) * z[j]);
    }
};
struct Stats {
    i64 binary = 0, eligible = 0, high[MAXN]{}, probes[MAXN]{}, peak[MAXN]{};
    vector<i64> values, above, exc;
    vector<Square> squares;
    void merge(Stats &a) {
        binary += a.binary;
        eligible += a.eligible;
        for (int j = 0; j < MAXN; ++j) {
            high[j] += a.high[j];
            probes[j] += a.probes[j];
            peak[j] = max(peak[j], a.peak[j]);
        }
        for (auto &x : a.squares)
            squares.push_back(move(x));
        values.insert(values.end(), a.values.begin(), a.values.end());
        above.insert(above.end(), a.above.begin(), a.above.end());
        exc.insert(exc.end(), a.exc.begin(), a.exc.end());
    }
};
struct Traversal {
    Stats &st;
    const Component *chosen[MAXN];
    int sizes[MAXN];
    Graph binary(int count) const {
        Graph g;
        int i = 0;
        for (int k = 0; k < count; ++k) {
            Graph a = chosen[k]->g.unpack(sizes[k]);
            for (int j = 0; j < MAXN && a.r[j]; ++j)
                g.r[i + j] = (a.r[j] << i);
            int size = 0;
            while (size < MAXN && a.r[size])
                ++size;
            i += size;
        }
        assert(i == n);
        return g;
    }
    void outward(const Graph &g, Full &H, i64 d, int first, int depth, vector<int> &history) {
        assert(depth < MAXN);
        H.inverse(d);
        Divider div(d);
        // H.adj is scratch. Retain the parent inverse across recursive calls.
        i64 K[MAXN][MAXN];
        for (int i = 0; i < n; ++i)
            for (int j = 0; j <= i; ++j)
                K[i][j] = H.adj[i][j];
        for (int i = 1; i < n; ++i)
            for (int j = 0; j < i; ++j) {
                int pair = i * n + j;
                if (pair < first)
                    continue;
                int sign = H.m[i][j] > 0 ? 1 : -1;
                i64 v = K[i][j];
                I minor = I(K[i][i]) * K[j][j] - I(v) * v;
                assert(minor > 0);
                i64 e = d + 2 * sign * v - div(minor);
                ++st.probes[depth];
                st.peak[depth] = max(st.peak[depth], e);
                if (e <= T)
                    continue;
                ++st.high[depth];
                if (baseline)
                    st.exc.push_back(e);
                history.push_back(pair);
                if (auto k = check_square(e))
                    st.squares.push_back({k, depth, g, history});
                if (e > parent_min) {
                    H.m[i][j] += sign;
                    H.m[j][i] += sign;
                    outward(g, H, e, pair, depth + 1, history);
                    H.m[i][j] -= sign;
                    H.m[j][i] -= sign;
                }
                history.pop_back();
            }
    }
    void leaf(int count, i64 d) {
        ++st.binary;
        if (baseline)
            st.values.push_back(d);
        i64 root = check_square(d);
        if (!root && d <= parent_min)
            return;
        auto g = binary(count);
        if (root)
            st.squares.push_back({root, 0, g, {}});
        if (d > parent_min) {
            ++st.eligible;
            if (baseline)
                st.above.push_back(d);
            Full H;
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    H.m[i][j] = i == j ? h : int((g.r[i] >> j) & 1);
            vector<int> hist;
            outward(g, H, d, 0, 1, hist);
        }
    }
    struct Scheme {
        vector<int> p;
        u64 suffix[MAXN + 1];
    };
    void rec(const Scheme &s, int at, MW prefix, u64 prod, size_t begin, size_t end) {
        int f = s.p[at];
        const auto &v = comps[f];
        u64 bound = mul_up(prod, s.suffix[at + 1]);
        bool last = at + 1 == int(s.p.size());
        for (size_t j = begin; j < end; ++j) {
            auto &a = v[j];
            if (mul_up(bound, a.score) <= score_limit)
                break;
            auto next = join(prefix, a.a);
            chosen[at] = &a;
            sizes[at] = f;
            if (last) {
                i64 d = D(next);
                if (d > T)
                    leaf(at + 1, d);
            } else {
                int g = s.p[at + 1];
                rec(s, at + 1, next, mul_up(prod, a.score), g == f ? j : 0, comps[g].size());
            }
        }
    }
};
size_t unique_count(vector<i64> &v) {
    sort(v.begin(), v.end());
    return unique(v.begin(), v.end()) - v.begin();
}
void prepare_outward() {
    // delta=3/5. Parent determinant is strictly greater than this floor.
    i64 b = (5 * (n - 3) - 3) * (5 * (n - 3) - 3) - 100;
    i64 q = 5 * (n - 5) - 3;
    parent_min = checked(I(T) + (I(T) * 400 - I(U2) * b) * 20 / (400 * q));
    if (n == 23 && T == 685000000LL * 685000000) {
        // Also exercise the weaker delta=0 bound and hence the
        // second outward level at this inexpensive calibration point.
        parent_min = checked(I(T) + (16 * I(T) - 396 * I(U2)) / 72);
    }
    if (baseline) {
        assert(parent_min >= 695000000LL * 695000000);
        parent_min = 695000000LL * 695000000;
    }
    cout << "PARENT " << parent_min << endl;
    diagpow[0] = 1;
    for (int i = 1; i <= n; ++i)
        diagpow[i] = diagpow[i - 1] * h;
    for (i64 i = 0; i < SMOD; ++i)
        sqtab[(i * i) % SMOD] = true;
}

// Exercise the normal outward recursion on four supplied binary controls.
// These parents are not inputs to either exhaustive search.
void test_parents() {
    prepare_outward();
    int count = 0;
    i64 d;
    while (cin >> d) {
        assert(d > parent_min);
        Graph g;
        Full H;
        for (int i = 0; i < n; ++i) {
            cin >> g.r[i];
            assert(cin && (g.r[i] & bit(i)) && g.r[i] <= ones(n));
            for (int j = 0; j < n; ++j) {
                H.m[i][j] = i == j ? h : int((g.r[i] >> j) & 1);
                if (j < i)
                    assert(H.m[i][j] == H.m[j][i]);
            }
        }
        Stats st;
        Traversal t{st, {}, {}};
        vector<int> history;
        t.outward(g, H, d, 0, 1, history);
        assert(history.empty() && st.probes[1] == n * (n - 1) / 2);
        cout << "CONTROL " << ++count << " " << st.probes[1] << " " << st.high[1] << " "
             << st.probes[2] << " " << st.high[2] << " " << st.squares.size() << "\n";
        for (auto &z : st.squares) {
            cout << "S " << z.k << " " << z.depth;
            for (int j = 0; j < n; ++j)
                cout << " " << z.g.r[j];
            for (int a : z.changes)
                cout << " " << a;
            cout << "\n";
        }
    }
    assert(cin.eof() && count == 4);
}

void unions() {
    prepare_outward();
    score_limit = U(T) * 72 * ONE / (U(101) * diagpow[n]);
    size_t cnt = 0;
    for (int i = 1; i <= n; ++i) {
        auto &v = comps[i];
        cnt += v.size();
        parallel_for(v.size(), [&](size_t j, int) { v[j].score = quality(i, v[j].a); }, 1024);
        sort(v.begin(), v.end(),
             [](auto &a, auto &b) { return a.score != b.score ? a.score > b.score : a.g < b.g; });
    }
    cout << "COMPONENTS " << cnt << " " << elapsed() << endl;
    struct Task {
        size_t id, lo, hi;
    };
    vector<Task> jobs;
    vector<Traversal::Scheme> schemes;
    constexpr int chunk = 256;
    for (auto &p : parts[n]) {
        Traversal::Scheme s{p.p, {}};
        int l = s.p.size();
        s.suffix[l] = ONE;
        for (int j = l - 1; j >= 0; --j) {
            auto &v = comps[s.p[j]];
            s.suffix[j] = v.empty() ? 0 : mul_up(s.suffix[j + 1], v[0].score);
        }
        if (s.suffix[0] <= score_limit)
            continue;
        auto &v = comps[s.p[0]];
        for (size_t j = 0; j < v.size() && mul_up(v[j].score, s.suffix[1]) > score_limit; j += chunk)
            jobs.push_back({schemes.size(), j, min(j + chunk, v.size())});
        schemes.push_back(move(s));
    }
    vector<Stats> counters(threads);
    parallel_for(
        jobs.size(),
        [&](size_t j, int id) {
            auto [i, lo, hi] = jobs[j];
            Traversal t{counters[id], {}, {}};
            t.rec(schemes[i], 0, {}, ONE, lo, hi);
        },
        1);
    Stats all;
    for (auto &v : counters)
        all.merge(v);
    cout << "BINARY " << all.binary << " " << all.eligible << " " << all.squares.size() << " " << elapsed()
         << endl;
    if (baseline)
        cout << "DISTINCT " << unique_count(all.values) << " " << unique_count(all.above) << " "
             << unique_count(all.exc) << endl;
    for (int i = 1; i < MAXN; ++i)
        if (all.probes[i])
            cout << "E " << i << " " << all.probes[i] << " " << all.high[i] << " " << all.peak[i] << "\n";
    sort(all.squares.begin(), all.squares.end(), [](const auto &a, const auto &b) {
        return tie(a.depth, a.k, a.g, a.changes) < tie(b.depth, b.k, b.g, b.changes);
    });
    for (auto &s : all.squares) {
        cout << "S " << s.k << " " << s.depth;
        for (int j = 0; j < n; ++j)
            cout << " " << s.g.r[j];
        for (int m : s.changes)
            cout << " " << m;
        cout << "\n";
    }
    cout << "END " << elapsed() << endl;
}
