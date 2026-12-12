#include <cstdio>
#include <cstdint>
#include <exception>
#include <stdexcept>
#include <utility>
#include <vector>

// RUP verifier. Literals are 2*variable + sign, negation is XOR 1.
// A proof window only uses earlier proved clauses and its own earlier rows.
// Any simplification of a working copy is by entailed unit assignments.
// The original clauses in the global database are immutable.
using U = unsigned;
using Row = std::vector<U>;
static void check(bool b, const char* message) {
    if (!b) throw std::runtime_error(message);
}

static U number() {
    U out = 0;
    for (U shift = 0; shift <= 28; shift += 7) {
        int ch = std::getc(stdin);
        check(ch != EOF, "early EOF");
        check(shift != 28 || ch < 8, "oversize integer");
        out |= static_cast<U>(ch & 127) << shift;
        if (ch < 128) {
            check(!shift || ch != 0, "noncanonical number");
            return out;
        }
    }
    throw std::runtime_error("illegal integer");
}

class Checker {
    struct Watch { U id, blocker; };
    std::vector<std::vector<Watch>> watch;
    std::vector<Row> db;
    Row visited;
    std::vector<int8_t> val;
    Row trail;
    bool closed = false;

    // 1 true, -1 false, 0 unassigned.
    void force(U x) {
        check(!val[x], "assignment collision");
        val[x] = 1;
        val[x ^ 1] = -1;
        trail.push_back(x);
    }
    void back(size_t pos) {
        while (trail.size() > pos) {
            U x = trail.back();
            val[x] = val[x ^ 1] = 0;
            trail.pop_back();
        }
    }

    void add_watch(U lit, U id, U blocker) {
        if (watch[lit].empty()) visited.push_back(lit);
        watch[lit].push_back({id, blocker});
    }

    // Propagate consequences of entries at or beyond pos. Even if a
    // watch index were missed the only effect would be to reject a proof.
    bool conflict(size_t pos) {
        while (pos < trail.size()) {
            U neg = trail[pos++] ^ 1;
            auto& ws = watch[neg];
            size_t remain = 0;
            for (size_t t = 0; t < ws.size(); ++t) {
                Watch w = ws[t];
                if (val[w.blocker] > 0) { ws[remain++] = w; continue; }
                check(w.id < db.size() && db[w.id].size() >= 2, "stale watch");
                auto& row = db[w.id];
                if (row[0] == neg) std::swap(row[0], row[1]);
                check(row[1] == neg && val[neg] < 0, "watch invariant");
                U x = row[0];
                if (val[x] <= 0) {
                    // row[1] is false. Check EVERY other literal besides
                    // x before accepting any new unit or contradiction.
                    size_t k = 2;
                    while (k < row.size() && val[row[k]] < 0) ++k;
                    if (k < row.size()) {
                        std::swap(row[1], row[k]);
                        add_watch(row[1], w.id, x);
                        continue;
                    }
                    if (val[x] < 0) {
                        ws[remain++] = {w.id, x};
                        while (++t < ws.size()) ws[remain++] = ws[t];
                        ws.resize(remain);
                        return true;
                    }
                    force(x);
                }
                ws[remain++] = {w.id, x};
            }
            ws.resize(remain);
        }
        return false;
    }

public:
    explicit Checker(U vars) :
        watch(2*vars+2), db(1), val(2*vars+2) {}
    void put(Row row, bool imported) {
        U id = db.size();
        db.emplace_back();
        if (closed) return;
        // The permanent assignments are consequences of the input.
        size_t k = 0;
        for (U x : row) {
            if (val[x] > 0) return;
            if (val[x] == 0) row[k++] = x;
        }
        row.resize(k);
        size_t pos = trail.size();
        if (!imported) {
            for (U x : row) force(x ^ 1);
            bool ok = conflict(pos);
            back(pos);
            check(ok, "RUP failed");
        }
        if (row.empty()) closed = true;
        else if (row.size() == 1) {
            force(row[0]);
            closed = conflict(pos);
        } else {
            add_watch(row[0], id, row[1]);
            add_watch(row[1], id, row[0]);
            db[id] = std::move(row);
        }
    }
    void reset() {
        for (U x : visited) watch[x].clear();
        visited.clear();
        db.resize(1);
        back(0);
        closed = false;
    }
    bool done() const { return closed; }
};

static void verify() {
    constexpr U block = 64;
    U vars = number(), source = number(), steps = number();
    check(vars && vars <= 10000000 && source && source <= 10000000 &&
          steps && steps <= 50000000, "invalid header");
    Checker checker(vars);
    std::vector<Row> proved(1);
    proved.reserve(source+steps+1);
    uint64_t imports = 0;
    uint64_t literals = 0;
    for (U i = 1; i <= source+steps; ++i) {
        if (i > source && (i-source-1)%block == 0) {
            checker.reset();
            U size = number(), index = 0;
            check(size < i, "too many imports");
            imports += size;
            for (U j = 0; j < size; ++j) {
                U delta = number();
                check(delta && delta < i-index, "bad import");
                index += delta;
                checker.put(proved[index], true);
            }
        }
        U len = number();
        bool axiom = i <= source;
        check(len <= vars && ((len == 0) == (i == source+steps)), "bad clause length");
        Row row;
        row.reserve(len);
        U v = 0;
        for (U j = 0; j < len; ++j) {
            U code = number();
            if (!axiom) code += v;
            check((code >> 1) > (v >> 1) && (code >> 1) <= vars, "invalid literal");
            row.push_back(code);
            v = code;
        }
        if (!axiom) {
            literals += len;
            checker.put(row, false);
        }
        proved.push_back(std::move(row));
    }
    check(checker.done(), "no contradiction");
    check(std::getc(stdin) == EOF && !std::ferror(stdin), "trailing bytes or read error");
    std::printf("%u source clauses, %u RUP clauses, %llu RUP literals, %llu imports, empty clause\n",
                source, steps, static_cast<unsigned long long>(literals), static_cast<unsigned long long>(imports));
}
int main() {
    try {
        verify();
        return 0;
    } catch (const std::exception& e) {
        std::fprintf(stderr, "rejected: %s\n", e.what());
        return 1;
    }
}
