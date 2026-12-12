#pragma once
// Order-23 sign realizability. Lemma 4 of R2_REPORT.md. The small
// finite-projective computations are checked by rank_r2.py.
struct Roots {
    int t = 0, u = 0, v = 0;
    void add(int size) {
        if (size < 2)
            return;
        int a = size - 1;
        t += a;
        if (a > u) {
            v = u;
            u = a;
        } else if (a > v) {
            v = a;
        }
    }
    int bound() const {
        if (u >= 6)
            return 6;
        if (u + v >= 5 || (t >= 6 && v >= 2))
            return 5;
        if (t >= 4 && u >= 2)
            return 4;
        return min(t, 3);
    }
};
// Maximum dimension of a totally isotropic subspace in the orthogonal
// complement of the nonsingular quotient of the row Gram over F_5.
int witt(const Marks &a, Mask reps) {
    constexpr int inv[5] = {0, 1, 3, 2, 4};
    int L[MAXN][MAXN];
    for (Mask z = reps; z; z &= z - 1) {
        int i = low(z);
        for (Mask y = reps; y; y &= y - 1) {
            int j = low(y);
            L[i][j] = (4 * a.val(i, j) + 9) % 5;
        }
    }
    int k = 0, det = 1;
    while (reps) {
        int i = -1;
        for (Mask z = reps; z; z &= z - 1) {
            int j = low(z);
            if (L[j][j]) {
                i = j;
                break;
            }
        }
        if (i < 0) {
            int b = -1;
            for (Mask z = reps; z && i < 0; z &= z - 1)
                for (Mask y = z & (z - 1); y; y &= y - 1)
                    if (L[low(z)][low(y)]) {
                        i = low(z);
                        b = low(y);
                        break;
                    }
            if (i < 0)
                break;
            for (Mask z = reps ^ bit(i); z; z &= z - 1) {
                int j = low(z);
                L[i][j] = L[j][i] = (L[i][j] + L[b][j]) % 5;
            }
            L[i][i] = (2 * L[i][b]) % 5;
        }
        int p = L[i][i];
        reps ^= bit(i);
        ++k;
        det = det * p % 5;
        for (Mask z = reps; z; z &= z - 1) {
            int j = low(z);
            int f = 5 - inv[p] * L[j][i] % 5;
            if (f == 5)
                continue;
            for (Mask y = z; y; y &= y - 1) {
                int q = low(y);
                L[j][q] = L[q][j] = (L[j][q] + f * L[i][q]) % 5;
            }
        }
    }
    return (23 - k) / 2 - ((k & 1) && (det == 2 || det == 3));
}
struct Rank5 {
    // 99 simply disables the optional split test.
    int limit = 99, groups = 0, stop = -1;
    Mask pieces[MAXN];
    Mask get_pieces(const Marks &a, int r) {
        Mask reps = 0, left = ones(r);
        while (left) {
            int i = low(left);
            reps |= bit(i);
            Mask g = bit(i);
            left ^= g;
            for (Mask b = left; b; b &= b - 1)
                if (a.twin(i, low(b)))
                    g |= bit(low(b));
            left &= ~g;
            if (!has_single_bit(g)) {
                pieces[groups++] = g;
                stop = max(stop, int(bit_width(g)));
            }
        }
        return reps;
    }
    bool prepare(const Marks &a, int r, i64 d) {
        Mask reps = get_pieces(a, r);
        if (!groups)
            return true;
        Roots roots;
        for (int i = 0; i < groups; ++i)
            roots.add(popcount(pieces[i]));
        int needed = roots.bound();
        int cap = 23 - r;
        for (; d % 5 == 0; d /= 5)
            ++cap;
        if (2 * needed > cap)
            return false;
        // Omit both optional tests when the corank from twins alone
        // is already large. Skipping a test can only admit extra cases.
        if (2 * needed + 2 <= 23 - popcount(reps))
            return true;
        limit = witt(a, reps);
        return needed <= limit;
    }
    // A row that splits the old differences gives a nonzero functional.
    // The retained differences must lie in its kernel.
    bool pass(Ind u) const {
        if (limit >= 99)
            return true;
        Roots roots;
        bool split = false;
        for (int i = 0; i < groups; ++i) {
            Mask g = pieces[i];
            if (!(u.plus || u.minus)) {
                int x = popcount(g & u.u), y = popcount(g) - x;
                split |= x && y;
                roots.add(x);
                roots.add(y);
            } else {
                int c = 0;
                for (Mask z : {u.plus, u.u & ~u.plus, ~(u.u | u.minus), u.minus}) {
                    int j = popcount(z & g);
                    roots.add(j);
                    c += j != 0;
                }
                split |= c > 1;
            }
        }
        return !split || roots.bound() < limit;
    }
};
