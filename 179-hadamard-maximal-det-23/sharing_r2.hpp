#pragma once
// Reuse the profiles toward a fixed 20-row parent for all its eligible
// 21-row children. This changes neither the pair criterion nor its labels.
struct Branch {
    Enc enc;
    Profile prof;
    int limit;
};
struct Option {
    Ind u;
    i64 f;
};
struct Sharing {
    Greedy &s;
    Work &w;
    Set &seen;
    vector<Branch> branches{};
    vector<Option> pool{};
    Mask pieces[MAXN]{};
    int groups = 0;
    i64 cap = 0;
    void save(Ind u, i64 e) {
        Marks b = s.a;
        b.add(s.r, u.u, u.plus, u.minus);
        Rank5 g;
        if (!g.prepare(b, s.r + 1, e))
            return;
        auto &br = branches.emplace_back();
        br.limit = g.limit;
        br.enc = forest(b, s.r + 1);
        auto &p = br.prof;
        p.u = u;
        p.e = e;
        i64 v = -s.d;
        for (int i = 0; i < s.r; ++i) {
            p.z[i] = s.zvec[i];
            v += p.z[i];
        }
        assert(v % 4 == 0);
        p.base = v / 4;
        cap = max(cap, e);
    }
    // Keep the 20-row order so the profiles in the common pool
    // have known labels. Form the bordered inverse in one step.
    void prepare(Greedy &g, const Branch &br) {
        int r = s.r;
        auto &a = br.prof;
        g.r = r + 1;
        g.a = s.a;
        g.a.add(r, a.u.u, a.u.plus, a.u.minus);
        g.d = a.e;
        g.rank5.limit = br.limit;
        g.rank5.get_pieces(g.a, r + 1);
        for (int i = 0; i < r; ++i)
            g.p[i].d = s.p[i].d;
        g.p[r].d = a.e;
        g.forms.prepare(r + 1, g.p, a.e);
        if (!g.forms.possible)
            return;
        Divider div(s.d);
        for (int i = 0; i < r; ++i) {
            for (int j = 0; j <= i; ++j)
                g.K[i][j] = g.K[j][i] = div(I(a.e) * s.K[i][j] + I(a.z[i]) * a.z[j]);
            g.K[r][i] = g.K[i][r] = -a.z[i];
        }
        g.K[r][r] = s.d;
        for (int i = 0; i <= r; ++i) {
            I q = 0;
            for (int j = 0; j <= r; ++j)
                q -= g.K[i][j];
            assert(q % 4 == 0);
            g.offsets[i] = checked(q / 4);
            g.order[i] = i;
        }
        sort(g.order, g.order + r + 1, [&](int i, int j) { return g.K[i][i] > g.K[j][j]; });
        g.p[r].prev = 0;
        for (int i = r - 1; i >= 0; --i)
            if (g.a.twin(i, r)) {
                g.p[r].prev = bit(i);
                break;
            }
    }
    void accept(PairSearch &pair, Ind u, int edge, i64 p) {
        auto &g = pair.s;
        Mask bitr = bit(s.r);
        if (g.p[s.r].prev && u.coord(low(g.p[s.r].prev)) < edge)
            return;
        if (edge > 0)
            u.u |= bitr;
        if (edge == 2)
            u.plus |= bitr;
        if (edge < 0)
            u.minus |= bitr;
        if (!g.rank5.pass(u) || !g.maximal(u, p))
            return;
        ++g.accepted;
        g.exceptional += u.exceptional();
        pair.add(u, p);
    }
    // Remove the last one in the intersection and add the first
    // available zero. This preserves order within the split cells.
    void allocate(PairSearch &pair, Mask u, Mask v, int edge, i64 p, int l, int rem) {
        if (rem == 0) {
            accept(pair, {v, 0, 0}, edge, p);
            return;
        }
        for (int i = l; i < groups; ++i) {
            Mask take = u & v & pieces[i], give = pieces[i] & ~(u | v);
            Mask y = v;
            for (int j = 1; j <= rem && take && give; ++j) {
                Mask t = bit(bit_width(take) - 1);
                y ^= t | bit(low(give));
                take ^= t;
                give &= give - 1;
                allocate(pair, u, y, edge, p, i + 1, rem - j);
            }
        }
    }
    void signed_combos(PairSearch &pair, const Profile &a, Ind b, I prod, const Divider &div, i64 stop) {
        i64 z = a.base - b.dot(a.z);
        for (int edge = -1; edge <= 2; ++edge) {
            i64 t = z + edge * s.d;
            I left = prod - I(t) * t;
            if (left <= I(stop) * s.d)
                continue;
            i64 p = div(left);
            ++pair.s.above;
            if (!pair.s.forms.pass(p))
                continue;
            accept(pair, b, edge, p);
        }
    }
    void process(const Branch &br) {
        Greedy g;
        prepare(g, br);
        ++w.cores;
        w.marked += !(br.enc.e == Packed());
        if (!g.forms.possible)
            return;
        auto &a = br.prof;
        PairSearch pair{g, w, seen};
        pair.Emax = 0;
        w.rows.clear();
        Divider div(s.d);
        if (groups)
            assert(s.d % (h - 1) == 0);
        i64 step = s.d / (h - 1);
        // e is the determinant of a largest 21-minor above this d.
        // Each 22-minor p that can participate must satisfy p*e>T*d.
        i64 lower = checked(I(T) * s.d / a.e);
        i64 need = checked(I(lower) * s.d / a.e);
        Mask split[MAXN];
        int k = 0;
        for (int x = 0; x < groups; ++x)
            if ((a.u.u & pieces[x]) && (~a.u.u & pieces[x]))
                split[k++] = pieces[x];
        for (auto &[u, f] : pool) {
            if (f <= need)
                break;
            if (f > a.e)
                continue;
            ++w.probes;
            I prod = I(a.e) * f;
            if (u.exceptional() || a.u.exceptional()) {
                auto consume = [&](Ind v) { signed_combos(pair, a, v, prod, div, lower); };
                permutations_of_second(a.u, u, pieces, groups, 0, consume);
                continue;
            }
            i64 z = a.base;
            for (Mask bits = u.u; bits; bits &= bits - 1)
                z -= a.z[low(bits)];
            int count = 0;
            for (int x = 0; x < k; ++x)
                count += min(popcount(a.u.u & u.u & split[x]), popcount(~(a.u.u | u.u) & split[x]));
            I minp = I(lower) * s.d;
            for (int t = 0; t <= count; ++t, z += step) {
                for (int edge = -1; edge <= 2; ++edge) {
                    i64 b0 = z + edge * s.d;
                    I total = prod - I(b0) * b0;
                    if (total <= minp)
                        continue;
                    ++g.above;
                    i64 p = div(total);
                    if (!g.forms.pass(p))
                        continue;
                    allocate(pair, a.u.u, u.u, edge, p, 0, t);
                }
            }
        }
        w.above += g.above;
        w.accepted += g.accepted;
        w.exceptional += g.exceptional;
        if (I(pair.Emax) * pair.Emax > I(T) * a.e)
            pair.evaluate();
    }
    void run() {
        auto saveit = [&](Ind u, i64 e) { save(u, e); };
        s.extend(0, n, {}, saveit);
        w.core_calls += s.calls;
        w.core_above += s.above;
        w.core_accepted += s.accepted;
        w.core_exceptional += s.exceptional;
        if (branches.empty())
            return;
        sort(branches.begin(), branches.end(), [](auto &a, auto &b) { return a.enc < b.enc; });
        branches.erase(
            unique(branches.begin(), branches.end(), [](auto &a, auto &b) { return a.enc == b.enc; }),
            branches.end());
        for (int i = 0; i < s.rank5.groups; ++i)
            pieces[groups++] = s.rank5.pieces[i];
        // Common pool. For every actual partner with 21-minor f,
        // T*d^2/e^2 < f <= e <= cap. Both divisions round down.
        i64 lower = checked((I(T) * s.d / cap) * s.d / cap);
        s.budget(lower);
        s.rank5.stop = -1;
        auto take = [&](Ind u, i64 t) {
            if (t <= cap)
                pool.push_back({u, t});
        };
        s.calls = 0;
        s.extend<true>(0, n, {}, take);
        w.calls += s.calls;
        w.poolrows += pool.size();
        sort(pool.begin(), pool.end(), [](auto &a, auto &b) { return a.f > b.f; });
        for (auto &br : branches)
            process(br);
    }
};
