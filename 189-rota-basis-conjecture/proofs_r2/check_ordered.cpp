// Ordered reverse unit propagation (positive LRAT hints only).
// The parent Python program supplies the actual clauses, in order, and
// then the proof. A derived clause may refer only to earlier clauses.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>

static int step = 0;
static void check(bool ok, const char* message) {
    if (!ok) {
        std::fprintf(stderr, "ordered RUP step %d: %s\n", step, message);
        std::exit(1);
    }
}

struct Input {
    unsigned char buf[65536];
    std::size_t pos = 0, end = 0;
    int get() {
        if (pos == end) {
            end = std::fread(buf, 1, sizeof buf, stdin);
            pos = 0;
            if (!end) return EOF;
        }
        return buf[pos++];
    }
    int number() {
        int c = get();
        bool neg = c == '-';
        if (neg) c = get();
        check('0' <= c && c <= '9', "missing number");
        int x = 0;
        do {
            check(x < 100000000, "excessive number");
            x = x * 10 + c - '0';
            c = get();
        } while ('0' <= c && c <= '9');
        check(c == ' ' || c == '\n', "invalid delimiter");
        last = c;
        return neg ? -x : x;
    }
    int last = 0;
} in;

int main() {
    int vars = in.number(), base = in.number();
    check(vars > 0 && vars < 1000000 && base > 0 && base < 5000000, "header");
    // Code a positive literal by 2*v, its negation by 2*v+1.
    // The complement of a code x is x^1.
    std::vector<std::vector<int>> clauses(1);
    auto read_clause = [&]() {
        std::vector<int> clause;
        while (int v = in.number()) {
            check(-vars <= v && v <= vars, "unknown variable");
            clause.push_back(2 * std::abs(v) + (v < 0));
        }
        return clause;
    };
    for (int i = 0; i < base; ++i) clauses.push_back(read_clause());
    std::vector<int> is_false(2 * vars + 2, 0);
    for (step = 1; step <= 10000000; ++step) {
        auto candidate = read_clause();
        check(in.last == ' ', "missing hints");
        for (int x : candidate) {
            check(is_false[x^1] != step, "tautology");
            is_false[x] = step;
        }
        bool conflict = false;
        while (in.last != '\n') {
            int id = in.number();
            check(id > 0 && std::size_t(id) < clauses.size(), "invalid hint");
            check(!conflict, "extra hint after contradiction");
            int unit = 0;
            for (int x : clauses[id]) {
                if (is_false[x] == step) continue;
                check(is_false[x^1] != step, "satisfied hint");
                check(unit == 0 || unit == x, "nonunit hint");
                unit = x;
            }
            if (!unit) conflict = true;
            else is_false[unit^1] = step;
        }
        check(conflict, "no unit conflict");
        if (candidate.empty()) {
            check(in.get() == EOF && std::feof(stdin), "trailing proof data");
            std::printf("%d\n", step);
            return 0;
        }
        clauses.push_back(std::move(candidate));
    }
    check(false, "proof too long");
}
