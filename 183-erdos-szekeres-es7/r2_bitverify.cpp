#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <vector>

// Independent grouped RUP check. One bit per goal in a group.
// Repeated full scans, no watched literals or backtracking.
using Word = uint64_t;
using Id = uint32_t;
using Row = std::vector<Id>;
static void need(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}
static Id read_uint() {
    Word sum = 0, power = 1;
    for (;;) {
        int b = std::getchar();
        need(b != EOF, "early EOF");
        sum += power * (b & 127);
        need(sum < (Word(1) << 31), "oversize integer");
        if (b < 128) {
            need(b || power == 1, "noncanonical number");
            return Id(sum);
        }
        need(power < (Word(1)<<28), "oversize integer");
        power *= 128;
    }
}

struct Premise {
    Id row;
    Word live;
};
static void prove() {
    const Id n = read_uint(), given = read_uint(), steps = read_uint();
    need(n && n <= 10000000 && given && given <= 10000000 &&
         steps && steps <= 50000000, "invalid header");
    std::vector<Row> db(1);
    db.reserve(given+steps+1);
    std::vector<Word> dead(2*n+2);
    Row dirty;
    std::vector<Premise> work;
    auto read_row = [&](bool source, bool final) {
        const Id size = read_uint();
        need(size <= n && (size == 0) == final, "bad clause length");
        db.emplace_back();
        Row &cl = db.back();
        cl.reserve(size);
        Id prev = 0;
        for (Id j=0; j<size; ++j) {
            const Id lit = (source ? 0 : prev) + read_uint();
            need(lit/2 > prev/2 && lit/2 <= n, "invalid literal");
            cl.push_back(lit);
            prev = lit;
        }
    };
    for (Id j=0; j<given; ++j) read_row(true, false);
    auto kill = [&](Id lit, Word mask) {
        if (mask && !dead[lit]) dirty.push_back(lit);
        dead[lit] |= mask;
    };
    for (Id base=0; base<steps; base+=64) {
        const Id len = std::min<Id>(64,steps-base);
        const Word all = ~Word(0) >> (64-len);
        work.clear();
        const Id count = read_uint();
        need(count <= given+base, "too many imports");
        Id id = 0;
        for (Id j=0; j<count; ++j) {
            const Id inc = read_uint();
            need(inc && inc <= given+base-id, "bad import");
            id += inc;
            work.push_back({id, all});
        }
        Word later = all;
        for (Id j=0; j<len; ++j) {
            const Word bit = Word(1) << j;
            read_row(false,base+j+1 == steps);
            for (Id lit : db.back()) kill(lit, bit);
            later &= ~bit;
            work.push_back({given+base+j+1, later});
        }
        Word open = all;
        while (open) {
            bool changed = false;
            for (Premise &p : work) {
                Word zero = p.live & open;
                if (!zero) continue;
                Word one = 0;
                // zero and one count the still nonfalse literals in the
                // inspected prefix, restricted to counts of zero and one.
                for (Id lit : db[p.row]) {
                    const Word f = dead[lit];
                    one = (one & f) | (zero & ~f);
                    zero &= f;
                    if (!(one | zero)) break;
                }
                open &= ~zero;
                if (one) {
                    for (Id lit : db[p.row]) {
                        Word units = one & ~dead[lit];
                        if (units & ~dead[lit ^ 1]) {
                            kill(lit ^ 1, units);
                            changed = true;
                        }
                    }
                    p.live &= ~one;
                }
            }
            need(changed || !open, "RUP failed");
        }
        for (Id lit : dirty) dead[lit] = 0;
        dirty.clear();
    }
    need(std::getchar() == EOF && !std::ferror(stdin), "trailing bytes or read error");
    std::printf("independent bitset check of %u RUP clauses passed\n", steps);
}
int main() {
    try {
        prove();
        return 0;
    } catch (const std::exception& e) {
        std::fprintf(stderr, "rejected: %s\n", e.what());
        return 1;
    }
}
