#!/usr/bin/env python3
"""Rota's basis conjecture in rank five. Track 189, Phase 2.

Run with Python 3.10+ and the local proofs_r2 directory. Pass --python
to use the independent Python proof reader even when C++17 is available.
Import arrange(rows, rank) for the constructive procedure. No proof file
or solver is needed by arrange.

The main verification chain is in verify_all. Each certificate has a
deterministic formula generator. The only optional subprocesses are a local C++17 compiler and its checker.
"""

from itertools import combinations, permutations, product
from pathlib import Path
import zlib

ROOT = Path(__file__).resolve().parent
V = range(5)
PAIRS = list(combinations(V, 2))
PERMS = list(permutations(V))


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def bits(mask):
    """Yield the one-bit submasks."""
    while mask:
        yield mask & -mask
        mask &= mask - 1


class Formula:
    def __init__(self):
        # Literal 1 is true and literal -1 is false.
        self.n = 1
        self.clauses = [(1,)]
        self.gates = {}

    def fresh(self):
        self.n += 1
        return self.n

    def add(self, *clause):
        if 1 in clause:
            return
        c = dict.fromkeys(x for x in clause if x != -1)
        if not any(-x in c for x in c):
            self.clauses.append(tuple(c))

    def disjunction(self, *lits):
        z = set(lits)
        if 1 in z:
            return 1
        z.discard(-1)
        if not z:
            return -1
        if len(z) == 1:
            return z.pop()
        if any(-x in z for x in z):
            return 1
        key = tuple(sorted(z))
        if key not in self.gates:
            v = self.gates[key] = self.fresh()
            for x in key:
                self.add(-x, v)
            self.add(-v, *key)
        return self.gates[key]

    def conjunction(self, *lits):
        return -self.disjunction(*(-x for x in lits))


def compare_lex(g, original, image):
    """Forbid a first difference of 1 in the original and 0 in the image."""
    same = 1
    require(len(original) == len(image), "incomplete comparison")
    for x, y in zip(original, image):
        if x != y:
            g.add(-same, -x, y)
            same = g.conjunction(same, g.disjunction(x, -y))


def rank_table(g, n=10, rank=5, groups=(31, 992)):
    """Necessary rank inequalities with independent marked groups."""
    table = {}

    def ge(s, k):
        if k <= 0:
            return 1
        if k > rank:
            return -1
        return table[s, k]

    for s in range(1 << n):
        lo = max((s & row).bit_count() for row in groups)
        hi = min(rank, s.bit_count())
        for k in range(1, rank + 1):
            v = table[s, k] = 1 if k <= lo else -1 if k > hi else g.fresh()
            if k > 1:
                g.add(-v, ge(s, k - 1))
            if k <= lo or k > hi:
                continue
            for x in bits(s):
                g.add(-ge(s ^ x, k), v)
                g.add(-v, ge(s ^ x, k - 1))
            if s.bit_count() > k:
                g.add(-v, *(ge(s ^ x, k) for x in bits(s)))
            for x, y in combinations(bits(s), 2):
                g.add(-v, -ge(s ^ x ^ y, k - 1), ge(s ^ x, k), ge(s ^ y, k))
        # Same submodular square when the top has a forced lower bound.
        for x, y in combinations(bits(s), 2):
            if lo and (s ^ x ^ y).bit_count() >= lo - 1:
                g.add(-ge(s ^ x ^ y, lo - 1), ge(s ^ x, lo), ge(s ^ y, lo))
    return ge


def two_rows():
    g = Formula()
    ge = rank_table(g)
    for i in V:
        g.add(ge((31 ^ (1 << i)) | (32 << i), 5))
    cycles = [p for p in PERMS if p[0] == 0 and p[1] < p[-1]]
    require(len(cycles) == 12, "cycle enumeration")
    active = {}
    for p in PERMS:
        lines = [(1 << i) | (32 << p[i]) for i in V]

        def direct(i, j):
            return ge(lines[i] | lines[j], 4)

        def spans(i, j, k):
            return ge(lines[i] | lines[j] | lines[k], 5)

        t = active[p] = g.fresh()
        # Under the counterhypothesis, a cyclic matching has a transversal.
        for order in cycles:
            g.add(
                t,
                *(-direct(order[i - 1], order[i]) for i in V),
                *(-spans(order[i - 2], order[i - 1], order[i]) for i in V),
            )
        # A labelled point on two lines must belong to every direct join.
        for i, j in permutations(V, 2):
            for y in bits(lines[i]):
                for c, d in PAIRS:
                    if i not in (c, d) and j not in (c, d):
                        g.add(
                            -t, ge(y | lines[j], 3), -direct(c, d), -ge(lines[c] | lines[d] | y, 5)
                        )
        # Two active matchings with a shared spanning triangle of skew
        # lines have the same transversal flat. Check the two switched pairs.
        for i, j in PAIRS:
            q = list(p)
            q[i], q[j] = q[j], q[i]
            q = tuple(q)
            if q >= p:
                continue
            a, b, c = (u for u in V if u not in (i, j))
            switched = ((1 << i) | (1 << j), (32 << p[i]) | (32 << p[j]))
            g.add(
                -t,
                -active[q],
                -direct(a, b),
                -direct(b, c),
                -direct(c, a),
                -spans(a, b, c),
                *(g.conjunction(*(-ge(z | line, 4) for line in lines)) for z in switched),
            )
    return g


def contracted_table(g):
    """Five ordinary positions of C, followed by five two-element blocks P."""
    block = [32 << i for i in V]
    table = {}

    def ge(s, k):
        if k <= 0:
            return 1
        if k > 5:
            return -1
        return table[s, k]

    def block_bound(s):
        count = (s >> 5).bit_count()
        if count <= 1:
            return 2 * count
        if count == 2:
            return 4 if any(s & block[i] and s & block[i - 1] for i in V) else 3
        if count == 3:
            consecutive = any(s & block[i] and s & block[i - 1] and s & block[i - 2] for i in V)
            return 5 if consecutive else 4
        return 5

    for s in range(1024):
        lo = max(block_bound(s), (s & 31).bit_count())
        hi = min(5, (s & 31).bit_count() + 2 * (s >> 5).bit_count())
        for k in range(1, 6):
            v = table[s, k] = 1 if k <= lo else -1 if k > hi else g.fresh()
            g.add(-v, ge(s, k - 1))
            for x in bits(s):
                g.add(-ge(s ^ x, k), v)
                g.add(-v, ge(s ^ x, k - 1 - int(x > 31)))
        for x, y in combinations(bits(s), 2):
            for k in range(max(1, lo - 1), hi + 1):
                g.add(-ge(s, k), -ge(s ^ x ^ y, k - 1), ge(s ^ x, k), ge(s ^ y, k))
                if x > 31:
                    g.add(-ge(s, k), -ge(s ^ x ^ y, k - 2), ge(s ^ x, k), ge(s ^ y, k - 1))
                    g.add(-ge(s, k), -ge(s ^ x ^ y, k - 2), ge(s ^ y, k), ge(s ^ x, k - 1))
                    g.add(-ge(s, k), -ge(s ^ x ^ y, k - 3), ge(s ^ x, k - 1), ge(s ^ y, k - 1))
    for i, j in PAIRS:
        g.add(*(ge(b | (1 << i) | (1 << j), 4) for b in block))
    for i in V:
        g.add(ge(block[i] | (1 << i), 3))
    return ge, block


def three_rows():
    g = Formula()
    ge, block = contracted_table(g)
    cycles = [p for p in PERMS if p[0] == 0 and p[1] < p[-1]]
    linked = {}

    def layout(p):
        return [block[i] | (1 << p[i]) for i in V]

    for p in PERMS:
        f = layout(p)
        independent = g.conjunction(*(ge(s, 3) for s in f))
        ring = g.disjunction(
            *(g.conjunction(*(ge(f[t[i]] | f[t[i - 1]], 5) for i in V)) for t in cycles)
        )
        distinct = g.conjunction(ring, *(ge(f[i] | f[j], 4) for i, j in PAIRS))
        v = linked[p] = g.conjunction(independent, distinct)
        # A nonloop common to all five closures escapes some C minus one.
        g.add(-v, *(g.conjunction(*(ge(s | (31 ^ (1 << m)), 5) for s in f)) for m in V))
        # Two spanning triples share at most one point up to parallelism.
        for i, j in PAIRS:
            for a in V:
                for m in V:
                    if m not in (i, j):
                        g.add(
                            -v,
                            -ge(f[i] | f[j], 5),
                            ge(f[i] | (1 << a), 4),
                            ge(f[j] | (1 << a), 4),
                            -ge(f[m] | (1 << a), 4),
                        )
    for p in PERMS:
        f = layout(p)
        for i, j in PAIRS:
            q = list(p)
            q[i], q[j] = q[j], q[i]
            q = tuple(q)
            if q >= p:
                continue
            # A spanning pair among the three unchanged triples forces
            # the same common point in the two layouts.
            guard = (-linked[p], -linked[q])
            a = ge(f[i] | (1 << p[j]), 4)
            b = ge(f[j] | (1 << p[i]), 4)
            g.add(*guard, -a, -b, -ge(block[i] | block[j], 4))
            for k in V:
                if k not in (i, j):
                    g.add(*guard, -a, -ge(block[i] | f[k], 5))
                    g.add(*guard, -b, -ge(block[j] | f[k], 5))

    # Simultaneously relabel the pairs and the normalized third row
    # by a dihedral symmetry, minimizing the ten spanning bits.
    def word(p):
        return [ge(f0[p[i]] | f0[p[j]], 5) for i, j in PAIRS]

    f0 = layout(tuple(V))
    first = word(V)
    for p in PERMS[1:]:
        if all((p[i] - p[i - 1]) % 5 in (1, 4) for i in V):
            compare_lex(g, first, word(p))
    return g


def verify_three_rows():
    g = three_rows()
    require((g.n, len(g.clauses)) == (2892, 43229), "three-row formula inventory")
    steps = certificate(g, "linked")
    require(steps == 18372, "unexpected size of second certificate")
    print(f"PASS linked third row with no common point, {steps:,} RUP steps", flush=True)


ORDERED = None
CERTIFIED = {}


def certificate(g, name):
    proof = (ROOT / "proofs_r2" / f"{name}.z").read_bytes()
    count = check_trace(g, proof)
    CERTIFIED[name] = count
    return count


def check_trace(g, compressed):
    """Use ordered unit propagation. Also allow a pure Python cross-check."""
    decoder = zlib.decompressobj()
    raw = decoder.decompress(compressed) + decoder.flush()
    require(decoder.eof and not decoder.unused_data and raw.endswith(b"\n"), "bad trace framing")
    if ORDERED is not None:
        import subprocess

        header = f"{g.n} {len(g.clauses)}\n".encode()
        cnf = "".join("".join(f"{v} " for v in cl) + "0\n" for cl in g.clauses).encode()
        result = subprocess.run([ORDERED], input=header + cnf + raw, capture_output=True)
        require(result.returncode == 0, result.stderr.decode(errors="replace"))
        return int(result.stdout)
    clauses = [None] + g.clauses
    done = False
    for step, line in enumerate(raw.splitlines(), 1):
        require(not done, "trailing data after empty clause")
        data = tuple(map(int, line.split()))
        i = data.index(0)
        clause, hints = data[:i], data[i + 1 :]
        require(all(0 < abs(x) <= g.n for x in clause), "invented proof variable")
        # Set exactly the candidate literals false, then propagate units.
        false = set(clause)
        require(not any(-x in false for x in false), "tautological proof step")
        conflict = False
        for index in hints:
            require(not conflict, "extra hint after contradiction")
            require(0 < index < len(clauses), "missing or forward reference")
            unknown = [x for x in clauses[index] if x not in false]
            if not unknown:
                conflict = True
                continue
            require(len(unknown) == 1 and -unknown[0] not in false, "nonunit proof hint")
            false.add(-unknown[0])
        require(conflict, f"unproved clause at step {step}")
        clauses.append(tuple(dict.fromkeys(clause)))
        done = not clause
    require(done, "no contradiction at end of trace")
    return len(clauses) - 1 - len(g.clauses)


def test_checker():
    test = Formula()
    for data in (b"0 1\n", b"0 2\n", b"-1 0 1\n", b"0\n", b"2 0 1\n"):
        try:
            check_trace(test, zlib.compress(data))
        except AssertionError:
            continue
        raise AssertionError("checker accepted false proof")
    extended = Formula()
    x, y = extended.fresh(), extended.fresh()
    extended.add(x)
    extended.add(-x, y)
    extended.add(-y)
    require(
        check_trace(extended, zlib.compress(b"3 0 2 3\n0 5 4\n")) == 2,
        "positive chained trace control",
    )
    for data in (
        b"0 3 2 4\n",
        b"0 5\n",
        b"0 2 3\n",
        b"0 2 3 4\n0 2 3 4\n",
        b"0 -1\n",
        b"3 -3 0 2 3\n",
        b"0 2 3 4 1\n",
        b"3 0 2 3\n",
    ):
        try:
            check_trace(extended, zlib.compress(data))
        except AssertionError:
            continue
        raise AssertionError("checker accepted malformed trace")
    try:
        check_trace(extended, zlib.compress(b"0 2 3 4\n") + b"extra")
    except AssertionError:
        pass
    else:
        raise AssertionError("checker ignored trailing compressed bytes")
    test.add(-1)
    require(check_trace(test, zlib.compress(b"0 2\n")) == 1, "positive trace control")


def verify_two_rows():
    g = two_rows()
    require((g.n, len(g.clauses)) == (2621, 43571), "formula inventory")
    steps = certificate(g, "cyclic")
    require(steps == 13847, "unexpected size of first certificate")
    print(f"PASS two-row cyclic capacity theorem, {steps:,} RUP steps", flush=True)


def verify_lift():
    """Exhaust numerical consequences of the linked layout for a single flat."""
    failures = set()
    for s in range(6):
        for a in product(range(3), repeat=5):
            if min(a) < max(0, s - 3) or max(a) > min(2, s):
                continue
            if s and not any(a):
                continue
            # Submodularity with two triples, of joint rank 4 or 5.
            if any(a[i] + a[j] < s - 2 + int((j - i) in (1, 4)) for i, j in PAIRS):
                continue
            delta = sum(a) - 2 * s
            require(delta >= -1, "larger capacity deficiency")
            if delta < 0:
                failures.add((s, tuple(sorted(a))))
            for k in V:
                if delta < 0 and s == 1 and a[k]:
                    continue
                new = min(2, s, a[k] + 1)
                require(sum(a) - a[k] + new >= 2 * s, "lift misses a blocker")
                if s == 2 and new == 2:
                    require(a[k] >= 1, "both omitted residuals were loops")
    require(
        failures == {(1, (0, 0, 0, 0, 1)), (2, (0, 0, 1, 1, 1)), (3, (1, 1, 1, 1, 1))},
        "wrong blocker list",
    )

    # Possible rank increments along an arbitrary adjacent pair X, X+x.
    # Only combinations respecting the quotient order are relevant.
    def lifted(r, q):
        return min(2, r, q + 1)

    for r in range(6):
        for q in range(max(0, r - 3), min(2, r) + 1):
            for dr, dq in ((0, 0), (1, 0), (1, 1)):
                if r + dr > 5 or q + dq > 2:
                    continue
                step = lifted(r + dr, q + dq) - lifted(r, q)
                require(0 <= step <= dr, "non-quotient lift")
                for t in range(r, 6):
                    for z in range(q, min(2, q + t - r) + 1):
                        for dt, dz in ((0, 0), (1, 0), (1, 1)):
                            if dt > dr or dz > dq or t + dt > 5 or z + dz > 2:
                                continue
                            if r + dr > t + dt or q + dq > z + dz:
                                continue
                            require(
                                lifted(t + dt, z + dz) - lifted(t, z) <= step,
                                "lift violates diminishing returns",
                            )
    print("PASS exact blocker profiles and single-column lift", flush=True)


def factor_pairs():
    """Representatives of two loopless 2-factors up to slot and row order."""

    def edges(p, order):
        return tuple(sorted(tuple(sorted((order[i], order[j]))) for i, j in enumerate(p)))

    def norm(p, q):
        return min(tuple(sorted((edges(p, w), edges(q, w)))) for w in PERMS)

    ds = [p for p in PERMS if all(i != p[i] for i in V)]
    types = ((1, 2, 3, 4, 0), (1, 0, 3, 4, 2))
    require(len(ds) == 44, "derangement inventory")
    require(
        {min(edges(p, w) for w in PERMS) for p in ds}
        == {min(edges(p, w) for w in PERMS) for p in types},
        "single factors",
    )
    representatives = {}
    for i, p in enumerate(types, 1):
        for q in ds:
            representatives.setdefault(norm(p, q), (100 * i + PERMS.index(q), p, q))
    # Cross-check coverage directly on all labelled edge-multiset pairs.
    identity = tuple(V)
    covered = set()
    for _, p, q in representatives.values():
        for w in PERMS:
            a, b = edges(p, w), edges(q, w)
            covered.add((a, b))
            covered.add((b, a))
    require(
        covered == {(edges(p, identity), edges(q, identity)) for p, q in product(ds, repeat=2)},
        "missed a labelled pair",
    )
    return sorted(representatives.values())


def reduce_overlap(g, ok, pairs):
    """No cyclic transfer on one side may strictly reduce common edge count."""

    def edges(f):
        used = {x for z in f for x in bits(z)}
        return [sum(1 << i for i in V if f[i] & x) for x in used]

    def overlap(a, b):
        return sum(min(a.count(x), b.count(x)) for x in set(a))

    before = overlap(*map(edges, pairs))
    for row in (0, 1):
        f, other = pairs[row], edges(pairs[1 - row])
        for k in (2, 3):
            for cycle in permutations(V, k):
                if cycle[0] != min(cycle):
                    continue
                for send in product(*(bits(f[i]) for i in cycle)):
                    if any(send[u - 1] & f[i] for u, i in enumerate(cycle)):
                        continue
                    a = f[:]
                    for u, i in enumerate(cycle):
                        a[i] = f[i] ^ send[u] ^ send[u - 1]
                    if overlap(edges(a), other) < before:
                        require(
                            all(v.bit_count() == 2 for v in a)
                            and all(v.bit_count() == 2 for v in edges(a)),
                            "bad transfer",
                        )
                        g.add(*(-ok[i, a[i]] for i in cycle))


def stabilize_mixed(g, ok, pairs):
    """Compare the 20 incident cross-pair truth values with all their images."""
    from collections import defaultdict

    def edges(group):
        return {x: sum(1 << i for i in V if group[i] & x) for y in group for x in bits(y)}

    fs = [edges(group) for group in pairs]
    seq = [(i, x, y) for i in V for x, y in product(bits(pairs[0][i]), bits(pairs[1][i]))]

    def actions(source, target, perm):
        groups = defaultdict(list)
        for x, slots in fs[source].items():
            groups[sum(1 << perm[i] for i in V if slots >> i & 1)].append(x)
        images = []
        for key, pre in groups.items():
            avail = [k for k in fs[target] if fs[target][k] == key]
            if len(avail) != len(pre):
                return []
            images.append([dict(zip(pre, a)) for a in permutations(avail)])
        return [{x: y for d in desc for x, y in d.items()} for desc in product(*images)]

    acts = set()
    for perm, order in product(PERMS, ((0, 1), (1, 0))):
        for a, b in product(actions(0, order[0], perm), actions(1, order[1], perm)):
            for row, move in enumerate((a, b)):
                require(
                    set(move) == set(fs[row]) and set(move.values()) == set(fs[order[row]]),
                    "non-bijective edge map",
                )
                for i in V:
                    require(
                        sum(move[x] for x in bits(pairs[row][i])) == pairs[order[row]][perm[i]],
                        "non-incidence-preserving symmetry",
                    )
            acts.add(tuple(ok[perm[i], a[x] | b[y]] for i, x, y in seq))
    original = tuple(ok[i, x | y] for i, x, y in seq)
    require(original in acts and len(set(original)) == 20, "bad mixed edge list")
    for act in sorted(acts):
        require(set(act) == set(original), "non-permutation on mixed bits")
        compare_lex(g, original, act)
    return len(acts)


def residual(p, q):
    g = Formula()
    labels = list(bits(1023))
    pairs = ([(1 << i) | (1 << p[i]) for i in V], [(32 << i) | (32 << q[i]) for i in V])
    ok = {}
    for j in V:
        d, e = pairs[0][j], pairs[1][j]
        for x in labels:
            ok[j, x] = 1 if x & (d | e) else g.fresh()
        for x, y in combinations(labels, 2):
            v = ok[j, x | y] = 1 if x | y in (d, e) else g.fresh()
            g.add(-v, ok[j, x])
            g.add(-v, ok[j, y])
        for x, y in combinations(labels, 2):
            for z in bits(1023 ^ x ^ y):
                g.add(-ok[j, x | y], -ok[j, z], ok[j, x | z], ok[j, y | z])

    # Reachability through the first j positions. The two masks are
    # row-local used-label sets. The final state is forbidden.
    history = []
    states = {(0, 0): 1}
    for j in V:
        after = {}
        for (used_d, used_e), active in states.items():
            for x, y in product(bits(31 ^ used_d), bits(31 ^ used_e)):
                key = (used_d | x, used_e | y)
                if key not in after:
                    after[key] = g.fresh() if j < 4 else -1
                g.add(-active, -ok[j, x | (y << 5)], after[key])
        history.append(after)
        states = after

    # For mixed sets impose their lower bounds directly.
    independent, thresholds = {}, {}
    for size in range(1, 6):
        for group in combinations(labels, size):
            s = sum(group)
            for j in V:
                thresholds[j, s] = (
                    g.disjunction(*(ok[j, x] for x in group)),
                    g.disjunction(*(ok[j, x | y] for x, y in combinations(group, 2))),
                )
            if not (s & 31 and s & 992):
                independent[s] = 1
                continue
            active = independent[s] = g.fresh()
            for x in group:
                t = s ^ x
                for j in V:
                    for low, high in zip(thresholds[j, t], thresholds[j, s]):
                        g.add(-independent[t], low, -high, active)
            values = [v for j in V for v in thresholds[j, s]]
            target = 2 * size - values.count(1)
            free = [v for v in values if abs(v) > 1]
            if target > 0:
                require(target <= len(free), "invalid residual threshold")
                for subset in combinations(free, len(free) - target + 1):
                    g.add(-active, *subset)
    reduce_overlap(g, ok, pairs)
    actions = stabilize_mixed(g, ok, pairs)
    g.residual_atoms = ok, independent, history  # For positive controls only.
    return g, actions


def verify_residual_lemma():
    specs = {
        127: (4, 3457, 34603, 48221),
        133: (20, 3897, 36339, 28945),
        134: (4, 3457, 34585, 85249),
        137: (4, 3481, 34593, 77086),
        140: (4, 3450, 34450, 66804),
        164: (20, 4117, 36739, 42327),
        227: (96, 4544, 39630, 21114),
        231: (32, 3819, 36193, 17981),
        261: (16, 3668, 35302, 22716),
    }
    cases = factor_pairs()
    require([i for i, p, q in cases] == sorted(specs), "factor cases")
    total = 0
    for i, p, q in cases:
        g, moves = residual(p, q)
        count = certificate(g, f"residual-{i}")
        require((moves, g.n, len(g.clauses), count) == specs[i], "residual case " + str(i))
        total += count
        print(f"PASS two-row lemma, case {i} ({count:,} steps)", flush=True)
    require(total == 410443, "residual certificate count")
    print(f"PASS nine two-row proofs ({total:,} derived clauses)", flush=True)


# Alternating determinant identities for the representable case.
PATTERNS = [(a, b, c, d, e) for a, b, c, d, e in PERMS if b < c and d < e and b < d]
PIVOTS = (0, 1, 2, 3, 4, 7)
# (I_0,...,I_14) = (I_t : t in PIVOTS) times EXTEND.
EXTEND = (
    (1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0),
    (0, 1, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0),
    (0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 1, 0, 0, -1, 0),
    (0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 1, -1, 0),
    (0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 0, 1, 1, 0, -1),
    (0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 1, -1),
)
# Alternating over the incoming row transforms the six pivot entries by TRANSFER.
TRANSFER = (
    (2, -4, 0, 0, 4, -4),
    (4, -2, 0, -4, 0, -4),
    (4, 0, 2, 0, -4, 0),
    (4, -4, 4, -2, 0, 0),
    (4, -4, -4, 0, 2, -4),
    (-4, -4, -4, 4, 4, -2),
)


def parity(t):
    return (-1) ** sum(a > b for a, b in combinations(t, 2))


SIGNS = {s: parity(s) for s in PERMS}


def bracket(z):
    return SIGNS.get(z, 0)


def invariant_value(pairs, pattern):
    """I on a tuple of exterior products of coordinate vectors."""
    (u, v), a, b, c, d = (pairs[i] for i in pattern)
    return bracket(a + b + (u,)) * bracket(c + d + (v,)) - bracket(a + b + (v,)) * bracket(
        c + d + (u,)
    )


def row_times(row, matrix):
    return tuple(sum(a * b for a, b in zip(row, col)) for col in zip(*matrix))


def verify_transfer():
    require(len(PATTERNS) == 15, "invariant inventory")
    for i, row in enumerate(TRANSFER):
        require(
            row_times(row, TRANSFER) == tuple(20 * int(i == j) for j in range(6)),
            "wrong transfer square",
        )
    # Index a bivector by the increasing pair of its coordinate subscripts.
    star = {}
    for pair in PAIRS:
        for i in V:
            if i not in pair:
                other = tuple(x for x in V if x not in pair and x != i)
                star[pair, i] = (other, bracket(pair + (i,) + other))
    # Enumerate directly. Each subscript must occur twice, since either
    # product of two determinants uses each of the five subscripts twice.
    balanced = []
    for z in product(PAIRS, repeat=5):
        seq = sum(z, ())
        if all(seq.count(i) == 2 for i in V):
            balanced.append(z)
    require(len(balanced) == 2040, "weight-space inventory")
    values = {z: tuple(invariant_value(z, p) for p in PATTERNS) for z in balanced}
    block = [p for p in PERMS if p[0] == 0 and set(p[1:3]) == {1, 2}]
    require(len(block) == 4, "four paired orders")
    for z in balanced:
        inp = tuple(values[z][i] for i in PIVOTS)
        require(row_times(inp, EXTEND) == values[z], "straightening identity")
        out = [0] * 6
        two = 0
        for perm in PERMS:
            coeff = SIGNS[perm]
            dual = []
            for t, i in zip(z, perm):
                if i in t:
                    break
                edge, factor = star[t, i]
                coeff *= factor
                dual.append(edge)
            else:
                y = values[tuple(dual)]
                for k, j in enumerate(PIVOTS):
                    out[k] += coeff * y[j]
                if perm in block:
                    two += coeff * y[0]
        require(tuple(out) == row_times(inp, TRANSFER), "alternating identity")
        # Characteristic two, central index 0, pairs 12 and 34.
        rect = sum(
            int(tuple(sorted((u, v))) == z[0])
            * bracket(z[1] + z[2] + (u,))
            * bracket(z[3] + z[4] + (v,))
            for u, v in product((1, 2), (3, 4))
        )
        require((two - rect) % 2 == 0, "binary-characteristic rectangle identity")
    print(
        "PASS 2,040 balanced coordinate monomials, 15 invariants, both transfer identities",
        flush=True,
    )


def pair_position(s):
    return PAIRS.index(tuple(sorted(s)))


def weights(p, pattern):
    _, j, k, ell, m = pattern
    pos = 10 * pair_position((ell, m)) + pair_position((p[j], p[k]))
    neg = 10 * pair_position((j, k)) + pair_position((p[ell], p[m]))
    return pos, neg


def check_complementary_minors():
    # Determinant monomials of B indexed by the row rho[j] in column j.
    # Their coefficients in complementary Laplace summands are signs of rho.
    def det_piece(seq, rho):
        rows = [rho[x] if which else x for x, which in seq]
        return bracket(tuple(rows))

    counts = set()
    for p in PERMS:

        def prefix(j, k):
            return ((j, 0), (p[j], 1), (k, 0), (p[k], 1))

        cols = []
        for pattern in PATTERNS:
            i, j, k, ell, m = pattern
            left, right = prefix(j, k), prefix(ell, m)
            pos, neg = weights(p, pattern)
            cols.append((left, right, i, p[i], pos, neg))
        for rho in PERMS:
            hits = {10 * pair_position((rho[u], rho[v])) + j for j, (u, v) in enumerate(PAIRS)}
            for left, right, i, b, pos, neg in cols:
                val = det_piece(left + ((i, 0),), rho) * det_piece(
                    right + ((b, 1),), rho
                ) - det_piece(left + ((b, 1),), rho) * det_piece(right + ((i, 0),), rho)
                require(
                    val == SIGNS[p] * SIGNS[rho] * (int(pos in hits) - int(neg in hits)),
                    "complementary-minor sign",
                )
                counts.add((pos, neg))
    reached = {0}
    while True:
        more = (
            reached
            | {j for i, j in counts if i in reached}
            | {i for i, j in counts if j in reached}
        )
        if more == reached:
            break
        reached = more
    require(len(reached) == 100, "disjoint-pair product disconnected")
    print("PASS complementary minors, all 216,000 coefficient signs and connectivity", flush=True)


def echelon5(rows):
    # Sparse row elimination. No numerical rank routine.
    pivots = {}
    for row in rows:
        rem = {j: x % 5 for j, x in enumerate(row) if x % 5}
        while rem:
            i = min(rem)
            a = rem[i]
            if i not in pivots:
                inv = pow(a, -1, 5)
                pivots[i] = {j: x * inv % 5 for j, x in rem.items()}
                break
            for j, b in pivots[i].items():
                t = (rem.get(j, 0) - a * b) % 5
                if t:
                    rem[j] = t
                else:
                    rem.pop(j, None)
    return list(pivots.values())


def verify_five():
    def equations():
        for p in PERMS:
            W = [weights(p, pattern) for pattern in PATTERNS]
            for j, col in enumerate(zip(*(a + b for a, b in zip(EXTEND, TRANSFER)))):
                row = [0] * 100
                for c, k in zip(col, PIVOTS):
                    pos, neg = W[k]
                    row[pos] += c
                    row[neg] -= c
                if j < 15:
                    pos, neg = W[j]
                    row[pos] -= 1
                    row[neg] += 1
                yield row

    sys = echelon5(equations())
    ker = [
        [int(h in a) + int(k in b) for a, b in product(PAIRS, repeat=2)]
        for h, k in product(V, repeat=2)
    ]
    require(len(sys) == 92 and len(echelon5(ker)) == 8, "wrong characteristic-five dimensions")
    require(
        all(sum(c * v[j] for j, c in row.items()) % 5 == 0 for v in ker for row in sys),
        "wrong kernel generators",
    )
    # A finite check for the translated four-root case in the report.
    beta = (0, 0, 1, 1, 2)

    def prod(xs):
        a = 1
        for x in xs:
            a = a * x % 5
        return a

    def poly(t):
        values = [t + x for x in beta]
        return (prod(values) - sum(prod(values[:i] + values[i + 1 :]) for i in V)) % 5

    require([poly(t) for t in V] == [0, 2, 3, 1, 0], "characteristic-five polynomial")
    require({3 * (beta[i] + beta[j]) % 5 for i, j in PAIRS} == {0, 1, 3, 4}, "four means")
    require(not any((3 * t * t + 2 * t - 4) % 5 == 0 for t in V), "quadratic over prime field")
    print("PASS characteristic-five kernel of dimension 8 and prime-field calculations", flush=True)


def verify_linear():
    verify_transfer()
    check_complementary_minors()
    verify_five()


def repeated_prefix():
    g = Formula()
    ge = rank_table(g)
    for i in V:
        g.add(ge((31 ^ (1 << i)) | (32 << i), 5))
    for cycle in PERMS:
        if cycle[0]:
            continue
        d = [1 << i for i in cycle]
        c = [32 << i for i in cycle]
        defects = []
        for j in V:
            d0, d1, d2, d3, d4 = d[j:] + d[:j]
            c0, c1, c2, c3, c4 = c[j:] + c[:j]
            defects.append(
                g.conjunction(
                    -ge(d0 | d1 | d2 | c2 | c3, 5),
                    -ge(d1 | d2 | d3 | c3 | c4, 5),
                    *(
                        ge((31 ^ z) | x, 5)
                        for x, z in ((c2, d3), (c2, d4), (c3, d4), (c3, d0), (c4, d0))
                    ),
                )
            )
        g.add(*(-ge((31 ^ d[i]) | c[i], 5) for i in V), *defects)
    return g


def verify_repeat():
    g = repeated_prefix()
    require((g.n, len(g.clauses)) == (1421, 23315), "two-copy formula inventory")
    steps = certificate(g, "repeat")
    require(steps == 1493, "unexpected size of repeat certificate")
    # In a rank-two contraction, 0 is a loop and positive numbers are
    # parallel-class names. The prescribed c_j escapes a singleton direction
    # whenever an earlier pair carries some other nonloop.
    count = 0
    for d in product(range(6), repeat=5):
        supp = set(d) - {0}
        if len(supp) < 2:
            continue
        if any(d[i] and d[i - 1] and d[i] != d[i - 1] for i in V):
            continue
        count += 1
        require(
            any(d[j] and d.count(d[j]) == 1 and (d[j - 1] or d[j - 2]) for j in V),
            "uncut projected directions",
        )
    require(count > 0, "missing rank-two tests")
    print(f"PASS repeated basis, {steps:,} RUP steps, {count} projected patterns", flush=True)


def verify_small_split():
    g = Formula()
    ge = rank_table(g, 9, 3, (7, 56, 448))
    for i in range(3):
        for start in (8, 64):
            g.add(ge((7 ^ (1 << i)) | (start << i), 3))
    orders = list(permutations(range(3)))
    for p, r in product(orders, repeat=2):
        g.add(*(-ge((1 << i) | (8 << p[i]) | (64 << r[i]), 3) for i in range(3)))
    require((g.n, len(g.clauses)) == (352, 4255), "rank-three formula inventory")
    steps = certificate(g, "rank-three")
    require(steps == 244, "rank-three trace length")
    # All rank-two matroids on three marked bases, with 1..6 parallel classes.
    orders = list(product((0, 1), repeat=3))
    for t in product(range(6), repeat=6):
        if any(t[2 * i] == t[2 * i + 1] for i in range(3)):
            continue
        require(
            any(
                all(t[2 * i + p[i]] != t[2 * ((i + 1) % 3) + 1 - p[(i + 1) % 3]] for i in range(3))
                for p in orders
            ),
            "no cyclic rank-two allocation",
        )
    print("PASS common flat of rank two or three, minor schedules", flush=True)


def rank_four_schedule(first):
    rows = (15, 240, 3840)
    pts = [list(bits(r)) for r in rows]
    g = Formula()
    ge = rank_table(g, 12, 4, rows)
    if first:
        # Match the second and third basis independently to the first.
        for i in range(4):
            for start in (16, 256):
                g.add(ge((15 ^ (1 << i)) | (start << i), 4))
        for x, y, z in zip(*pts):
            g.add(ge(x | y | z, 2))
        for i, j in combinations(range(4), 2):
            g.add(ge(273 * ((1 << i) | (1 << j)), 3))
    else:
        for x, y, z in product(*pts):
            g.add(ge(x | y | z, 2))
        for x, y, z in product(*(list(combinations(row, 2)) for row in pts)):
            g.add(ge(sum(x + y + z), 3))
    totals = 0
    for t, u in product(product(*pts), repeat=2):
        if t[0] >= u[0] or t[1] == u[1] or t[2] == u[2]:
            continue
        totals += 1
        L, H = sum(t), sum(u)
        rest = [list(bits(r & ~(L | H))) for r in rows]
        proper = g.conjunction(ge(L, 3), ge(H, 3), ge(L | H, 4))
        choices = []
        for order in product(range(2), repeat=3):
            p = [(rest[i][order[i]], rest[(i + 1) % 3][1 - order[(i + 1) % 3]]) for i in range(3)]
            y = [a | b for a, b in p]
            ok = g.conjunction(proper, *(ge(y[i] | y[i - 1], 4) for i in range(3)))
            if first:
                g.add(-ok)
                continue
            if (L, H, order) == (273, 546, (0, 0, 0)):
                g.add(ok)
            choices.append(ok)
            for x1, x2 in p:
                for a, b in ((x1, x2), (x2, x1)):
                    for U, W in ((L, H), (H, L)):
                        g.add(-ok, ge(U | a, 4), -ge(W | a, 4), -ge(U | b, 4))
            for s in y:
                g.add(-ok, ge(L | s, 4), ge(H | s, 4))
        if not first:
            g.add(*(-ok for ok in choices))
    require(totals == 864, "two-triple inventory")
    return g


def verify_four_schedule():
    for first, name, n, base, size in (
        (True, "schedule-existence", 12217, 144187, 67063),
        (False, "schedule-choice", 12217, 242082, 12591),
    ):
        g = rank_four_schedule(first)
        require((g.n, len(g.clauses)) == (n, base), "rank-four program inventory")
        steps = certificate(g, name)
        require(steps == size, "rank-four proof length")
    # Effective losses (q on the three pairs, q on the two triples).
    bad = set()
    for u in range(5):
        for p in product(range(3), repeat=3):
            for h in product(range(2), repeat=2):
                if max(p + h) > u or min(p) < u - 2 or min(h) < u - 3:
                    continue
                if any(a + b < u for a, b in combinations(p, 2)) or sum(h) < u - 2:
                    continue
                if sum(p + h) < 2 * u:
                    bad.add((u, p, h))
    require(bad == {(2, (1, 1, 1), (0, 0))}, "extra rank-four failure mode")
    # Every singleton/pair is projected to a loop (0) or one of at most
    # three nonloop directions of the three complementary pairs.
    maximum = [0] * 4
    for x in product(range(4), repeat=6):
        loops = x.count(0)
        if loops > 3:
            continue
        count = 0
        for t in product(range(2), repeat=3):
            classes = [
                {x[2 * i + t[i]], x[2 * ((i + 1) % 3) + 1 - t[(i + 1) % 3]]} - {0} for i in range(3)
            ]
            if all(len(c) == 1 for c in classes) and len(set.union(*classes)) == 3:
                count += 1
        maximum[loops] = max(maximum[loops], count)
    require(maximum == [1, 1, 2, 4], "incorrect orientation multiplicities")
    print("PASS rank-four scheduling and shared flats of ranks one and four", flush=True)


def count_bit(g, literals, k):
    counts = [1] + [-1] * k
    for v in literals:
        for i in range(k, 0, -1):
            counts[i] = g.disjunction(counts[i], g.conjunction(v, counts[i - 1]))
    return counts[k]


def no_repair_high_girth(d):
    # Three columns Y, B, C of five entries each. Colors run along rows.
    g = Formula()
    labels = [1 << x for x in range(15)]
    colors = [sum(1 << (5 * j + i) for j in range(3)) for i in V]
    guaranteed = [31 << 5, 31 << 10] + [31 ^ (1 << i) for i in range(d)] + colors
    cache = {0: 1}

    def ind(s):
        if s not in cache:
            cache[s] = 1 if s.bit_count() < 4 or any(s & u == s for u in guaranteed) else g.fresh()
        return cache[s]

    g.add(-ind((1 << d) - 1))
    g.add(-ind(31))
    for k in (4, 5):
        for elements in combinations(labels, k):
            s = sum(elements)
            t = ind(s)
            for x in elements:
                g.add(-t, ind(s ^ x))
            for z in bits(32767 ^ s):
                for x, y in combinations(elements, 2):
                    a = s ^ x ^ y
                    g.add(-t, -ind(a | z), ind(a | x | z), ind(a | y | z))
    orders = list(permutations(range(3)))
    for p in product([orders[0]], orders, orders, orders, orders):
        columns = [sum(1 << (5 * p[i][j] + i) for i in V) for j in range(3)]
        g.add(*(-ind(y) for y in columns))
        if d == 4:
            for y in columns:
                guard = [-ind(v) for v in columns if v != y]
                for x in bits(y):
                    g.add(*guard, -ind(y ^ x), *(-ind(y ^ z) for z in bits(y ^ x)))
    outside_h = [ind(30 | (32 << i)) for i in V]
    outside_k = [ind(((1 << d) - 2) | (32 << i)) for i in V]
    if d == 5:
        g.add(outside_h[0])
        g.add(outside_h[1])
    else:
        g.add(count_bit(g, outside_h, 2))
        g.add(count_bit(g, outside_k, 3))
        for i in range(1, 4):
            g.add(-outside_h[i], outside_h[i - 1])
            g.add(-outside_k[i], outside_k[i - 1])
    return g


def verify_high_girth():
    for d, n, base, size in ((5, 4352, 404251, 10746), (4, 4380, 423909, 2413)):
        g = no_repair_high_girth(d)
        require((g.n, len(g.clauses)) == (n, base), "local repair formula inventory")
        steps = certificate(g, f"girth-four-{d}")
        require(steps == size, "local repair proof size")
    # Four donors, each with at least one entry outside H and two outside K.
    # No donor of the required type would force all four to meet K in three.
    possible = [(a, b) for a in range(1, 6) for b in range(max(a, 2), 6) if not (a >= 2 and b >= 3)]
    for q in product(possible, repeat=4):
        require(sum(a for a, b in q) < 8 or sum(b for a, b in q) < 12, "missed eligible donor")
    print("PASS rank five of girth at least four, both local repair traces", flush=True)


# The repair proof deals with three columns at a time.  Bits are labels,
# not points of the simplification.  Parallel copies have distinct bits.
Y_COL, B_COL, C_COL = 31, 31 << 5, 31 << 10
ROWS = [(1 + 32 + 1024) << i for i in V]


def partitions():
    choices = list(permutations(range(3)))
    for p in product([choices[0]], choices, choices, choices, choices):
        yield tuple(sum(1 << (5 * p[i][j] + i) for i in V) for j in range(3))


PARTITIONS = list(partitions())


def independent_bits(g, known):
    cache = {0: 1}
    g.local_atoms = cache  # For positive controls only.

    def ind(s):
        if s not in cache:
            require(0 < s < (1 << 15) and s.bit_count() <= 5, "local subset")
            cache[s] = 1 if s.bit_count() == 1 or any(s & u == s for u in known) else g.fresh()
        return cache[s]

    return ind


def local_axioms(g, ind):
    labels = [1 << i for i in range(15)]
    for k in range(2, 6):
        for items in combinations(labels, k):
            s = sum(items)
            t = ind(s)
            for x in items:
                g.add(-t, ind(s ^ x))
            # Augment a+z by one of x,y from the independent set a+x+y.
            for z in bits((1 << 15) - 1 - s):
                for x, y in combinations(items, 2):
                    a = s ^ x ^ y
                    g.add(-t, -ind(a | z), ind(a | z | x), ind(a | z | y))

    # A rank-t flat cannot be saturated by three different rows.
    for t in (1, 2, 3):
        for rows in combinations(ROWS, 3):
            for parts in product(*(list(combinations(bits(row), t)) for row in rows)):
                g.add(*(ind(sum(w)) for w in combinations(sum(parts, ()), t + 1)))


def repair_problem(d):
    """A rank-four column and two bases, with no immediate improvement."""
    g = Formula()
    known = [B_COL, C_COL] + [Y_COL ^ (1 << i) for i in range(d)] + ROWS
    ind = independent_bits(g, known)
    g.add(-ind((1 << d) - 1))
    g.add(-ind(Y_COL))
    local_axioms(g, ind)
    for cols in PARTITIONS:
        g.add(*(-ind(y) for y in cols))
        if d == 5:
            continue
        for y in cols:
            guard = [-ind(v) for v in cols if v != y]
            # Every independent deletion gives a lower bound of four.
            if d == 3:
                rank4 = g.disjunction(*(ind(y ^ x) for x in bits(y)))
                guard.append(-rank4)
            # At size four this test already entails the lower bound.
            g.add(*guard, *(-ind(sum(s)) for s in combinations(bits(y), d)))
    return g, ind


def isolated_donor(d):
    """B has no K entry and its sole H outsider is at noncircuit color d."""
    g, ind = repair_problem(d)
    for i in V:
        g.add(ind(((1 << d) - 2) | (32 << i)))
        h = ind(30 | (32 << i))
        g.add(h if i == d else -h)
    c = [ind(30 | (1024 << i)) for i in V]
    g.add(count_bit(g, c, 3))
    for i in range(1, d):
        g.add(-c[i], c[i - 1])
    return g


def forbid_isolated(g, ind, d):
    """Apply the proved exclusion after every possible rearrangement."""
    for cols in PARTITIONS:
        for y in cols:
            row = [y & r for r in ROWS]
            guard = [-ind(u) for u in cols if u != y]
            for t in combinations(V, d):
                x = row[t[0]]
                z = sum(row[i] for i in t)
                bad = guard + [ind(z)] + [-ind(y ^ row[i]) for i in t]
                if 1 in bad:
                    continue
                for b in cols:
                    if b == y:
                        continue
                    entry = [b & r for r in ROWS]
                    avoid = [-ind((z ^ x) | u) for u in entry]
                    escape = [ind((y ^ x) | u) for u in entry]
                    for i in V:
                        if i not in t:
                            g.add(*bad, *avoid, *(escape[j] for j in V if j != i))


def repair(d):
    g, ind = repair_problem(d)
    b = [ind(30 | (32 << i)) for i in V]
    c = [ind(30 | (1024 << i)) for i in V]
    g.add(count_bit(g, b, 2))
    for j in range(3, 6):
        g.add(count_bit(g, b, j), -count_bit(g, c, j))
    if d == 3:
        # Bases of K, the two intermediate planes, and H.
        for flat, minimum in ((6, 8), (14, 5), (22, 5), (30, 4)):
            g.add(count_bit(g, [ind(flat | u) for u in bits(B_COL | C_COL)], minimum))
    if d < 5:
        forbid_isolated(g, ind, d)
    if d == 4:
        g.add(count_bit(g, [ind(14 | (32 << i)) for i in V], 3))
    if d >= 4:
        many = count_bit(g, b, 3)
        if d == 5:
            g.add(many, count_bit(g, c, 2))
            for i in V:
                g.add(many, -b[i], -c[i])
        for i, j in permutations(V, 2):
            line = (1 << i) | (1 << j)
            # Always check the circuit rows when d=4. In all other
            # situations impose the crossing cut only at h_B >= 3.
            active = 1 if d == 4 and i < 4 and j < 4 else many
            g.add(-active, ind(line | (32 << j)), ind(line | (1024 << i)))

    def profile(p):
        return [ind((B_COL ^ (32 << i)) | (1 << j)) for i in p for j in p if i != j]

    original = profile(V)
    for p in PERMS[1:]:
        if max(p[:d]) < d:
            compare_lex(g, original, profile(p))
    return g


def three_distinct_planes():
    # Three triples in the rank-four truncation.
    g = Formula()
    rows = (7, 56, 448)
    ge = rank_table(g, 9, 4, rows)
    for a, b in combinations(rows, 2):
        g.add(ge(a | b, 4))
    for k in (1, 2):
        for p in product(*(list(combinations(bits(r), k)) for r in rows)):
            g.add(ge(sum(sum(p, ())), k + 1))
    for a, b in product(permutations(bits(rows[1])), permutations(bits(rows[2]))):
        cols = [(1 << j) | a[j] | b[j] for j in range(3)]
        g.add(*(-ge(u, 3) for u in cols), *(-ge(x | y, 4) for x, y in combinations(cols, 2)))
    return g


def two_defects():
    # Two deficient columns Y, C and one good column B. Normalize the
    # first two elements of Y into its circuit, both deletions independent.
    g = Formula()
    known = [B_COL, 30, 29] + ROWS
    ind = independent_bits(g, known)
    g.add(-ind(Y_COL))
    g.add(-ind(C_COL))
    local_axioms(g, ind)
    for cols in PARTITIONS:
        for y in cols:
            for x in bits(y):
                g.add(*(-ind(v) for v in cols if v != y), -ind(y ^ x))
    b = [ind(30 | x) for x in bits(B_COL)]
    c = [ind(30 | x) for x in bits(C_COL)]
    g.add(*c, count_bit(g, b, 3))
    y_circuit = [ind(Y_COL ^ x) for x in bits(Y_COL)]
    c_circuit = [ind(C_COL ^ x) for x in bits(C_COL)]
    g.add(count_bit(g, c_circuit, 2))
    for j in range(3, 6):
        g.add(count_bit(g, y_circuit, j), -count_bit(g, c_circuit, j))
    # If y_i is not on the circuit, the other four entries of Y
    # span a plane. For those shared with four C entries, B has at
    # least three entries outside that plane.
    for i in range(2, 5):
        plane = 30 ^ (1 << i)
        g.add(
            y_circuit[i],
            count_bit(g, [ind(plane | x) for x in bits(B_COL)], 3),
            count_bit(g, [ind(plane | x) for x in bits(C_COL)], 2),
        )
    for i in range(1, 5):
        same = 1
        for seq in (y_circuit, c_circuit, b, c):
            g.add(-same, -seq[i], seq[i - 1])
            same = g.conjunction(same, g.disjunction(-seq[i - 1], seq[i]))
    return g


def verify_early_steps():
    for name, make, n, base, steps in (
        ("three-planes", three_distinct_planes, 734, 11240, 2988),
        ("two-defects", two_defects, 5013, 446064, 37115),
    ):
        g = make()
        require((g.n, len(g.clauses)) == (n, base), "initial three-column formula")
        require(certificate(g, name) == steps, "initial three-column certificate")
        print(f"PASS {name}, {steps:,} steps", flush=True)


def verify_donor_selection():
    from itertools import combinations_with_replacement

    require(len(PARTITIONS) == len(set(PARTITIONS)) == 1296, "local partitions")
    for cols in PARTITIONS:
        require(
            sum(cols) == (1 << 15) - 1
            and all((v & r).bit_count() == 1 for v in cols for r in ROWS),
            "non-rainbow partition",
        )
        require(all(u & v == 0 for u, v in combinations(cols, 2)), "repeated label")
    # If all four donors have two H outsiders, at most two colors
    # occur only once among the outsiders.
    for four in combinations_with_replacement(PAIRS, 4):
        degrees = [sum(i in p for p in four) for i in V]
        if min(degrees) >= 1 and degrees.count(1) <= 2:
            require(
                any(set(p).isdisjoint(q) for p, q in combinations(four, 2)),
                "no disjoint pair of donors",
            )
    # d=4, maximum number of H outsiders and at least three K outsiders.
    signatures = [(a, b) for a in range(1, 6) for b in range(max(a, 2), 6)]
    for q in combinations_with_replacement(signatures, 4):
        if sum(a for a, b in q) >= 8 and sum(b for a, b in q) >= 12:
            h = max(a for a, b in q)
            require(h >= 2 and any(a == h and b >= 3 for a, b in q), "no d=4 donor")
    # d=3, numbers of entries INSIDE K, J, J', H in a donor basis.
    types = [
        (m, j, t, h)
        for m, j, t, h in product(range(3), range(4), range(4), range(5))
        if m <= min(j, t) and j + t <= h + m
    ]

    def within(group, bound):
        return all(sum(v) <= limit for v, limit in zip(zip(*group), bound))

    count = 0
    for four in combinations_with_replacement(types, 4):
        if within(four, (4, 8, 8, 12)):
            count += 1
            require(
                any(within(pair, (2, 5, 5, 6)) for pair in combinations(four, 2)),
                "no d=3 donor pair",
            )
    require((len(types), count) == (59, 257494), "d=3 selection count")
    print("PASS donor selections, including 257,494 four-donor profiles", flush=True)


def verify_repair():
    verify_donor_selection()
    table = (
        ("repair-five", repair, (5,), 7358, 434547, 154131),
        ("isolated-four", isolated_donor, (4,), 4849, 428740, 39219),
        ("repair-four", repair, (4,), 5430, 468118, 180092),
        ("isolated-three", isolated_donor, (3,), 5065, 430235, 29727),
        ("repair-three", repair, (3,), 5608, 569587, 77006),
    )
    total = 0
    for name, make, args, n, base, size in table:
        g = make(*args)
        require((g.n, len(g.clauses)) == (n, base), f"{name} formula inventory")
        steps = certificate(g, name)
        require(steps == size, f"{name} proof length")
        total += steps
        print(f"PASS {name} with {steps:,} steps", flush=True)
        del g
    require(total == 480175, "local repair certificate inventory")
    print(f"PASS all local repair proofs ({total:,} derived clauses)", flush=True)


# A constructive reading of the local implications.  A state is a list of
# five columns. Each column is a tuple of point names in input-row order.
def construct_sparse(rows, rank, choose_bad=False):
    from collections import Counter

    def inside(t, x):
        return rank(t + (x,)) == rank(t)

    def outsiders(t, b):
        return [i for i in V if not inside(t, b[i])]

    def circuit(y):
        require(rank(y) == 4, "expected a rank-four column")
        return [i for i in V if rank(y[:i] + y[i + 1 :]) == 4]

    def fresh_columns(triples):
        for labels in PARTITIONS:
            yield [
                tuple(triples[i][((s & ROWS[i]).bit_length() - 1) // 5] for i in V) for s in labels
            ]

    def audit(cols):
        require(
            len(cols) == 5
            and all(Counter(row) == Counter(col[i] for col in cols) for i, row in enumerate(rows)),
            "row occurrence lost",
        )
        require(min(map(rank, cols)) >= 4, "column loss")
        return sum(rank(c) == 5 for c in cols)

    # Choose the first two bases. The second uses a one-position repair
    # if necessary. Pick earliest labels to avoid non-deterministic search.
    rest = [list(row) for row in rows]
    cols = []
    for _ in range(2):
        u = ()
        for row in rest[:4]:
            u += (next(x for x in row if not inside(u, x)),)
        if all(inside(u, x) for x in rest[4]):
            i, v = next((i, x) for i in range(4) for x in rest[i] if not inside(u, x))
            u = u[:i] + (v,) + u[i + 1 :]
        u += (next(x for x in rest[4] if not inside(u, x)),)
        require(rank(u) == 5, "initial base")
        for a, b in zip(rest, u):
            a.remove(b)
        cols.append(u)

    # A complete search of the 1,296 options also suffices for startup.
    choices = (z for z in fresh_columns(rest) if min(map(rank, z)) >= 4)
    start = min(choices, key=lambda a: sum(map(rank, a))) if choose_bad else next(choices)
    cols.extend(start)
    good = audit(cols)
    initial = good
    rounds = 0

    # Reduce two defects to at most one by changing only three columns.
    while good < 4:
        weak = [i for i, c in enumerate(cols) if rank(c) == 4]
        strong = [i for i, c in enumerate(cols) if rank(c) == 5]
        pairs = list(combinations(weak, 2))
        u, v = max(pairs, key=lambda p: rank(cols[p[0]] + cols[p[1]]))
        y, z = cols[u], cols[v]

        def eligible(b):
            if rank(y + z) == 4:
                return len(outsiders(y, b)) >= 3
            for i in V:
                t = y[:i] + y[i + 1 :]
                if rank(t) == 3 and len(outsiders(t, z)) <= 1 and len(outsiders(t, b)) < 3:
                    return False
            return True

        w = next(i for i in strong if eligible(cols[i]))
        picks = (u, v, w)
        triples = [tuple(cols[j][i] for j in picks) for i in V]
        result = next(h for h in fresh_columns(triples) if sum(map(rank, h)) >= 14)
        for i, col in zip(picks, result):
            cols[i] = col
        old, good = good, audit(cols)
        require(good > old and rounds < 2, "stalled before a near solution")
        rounds += 1
    early = rounds

    def isolated(y, b):
        support = circuit(y)
        t = tuple(y[i] for i in support)
        outside = outsiders(y, b)
        return len(outsiders(t, b)) == 5 and len(outside) == 1 and outside[0] not in support

    def works(y, b, c):
        d = len(circuit(y))
        t = tuple(y[i] for i in circuit(y))
        if d == 3:
            pair = b + c
            middle = [t + (y[i],) for i in V if i not in circuit(y)]
            return (
                sum(not inside(t, x) for x in pair) >= 8
                and all(sum(not inside(j, x) for x in pair) >= 5 for j in middle)
                and sum(not inside(y, x) for x in pair) >= 4
                and len(outsiders(y, b)) >= len(outsiders(y, c))
            )
        ob, oc = outsiders(y, b), outsiders(y, c)
        if len(ob) != max(len(outsiders(y, u)) for u in cols):
            return False
        if d == 5 and len(ob) == 2:
            return set(ob).isdisjoint(oc) and len(oc) == 2
        if d == 4 and len(outsiders(t, b)) < 3:
            return False
        where = circuit(y) if d == 4 and len(ob) == 2 else V
        return all(
            rank((y[i], y[j], b[j])) == 3 or rank((y[i], y[j], c[i])) == 3
            for i, j in permutations(where, 2)
        )

    # From a near solution, allow a same-size step only if it exhibits
    # the isolated-donor pattern, which forces an immediate improvement.
    forced = None
    while good == 4:
        u = next(i for i, c in enumerate(cols) if rank(c) == 4)
        y = cols[u]
        rest = [i for i in V if i != u]
        support = circuit(y)
        d = len(support)
        if d == 2:
            i = support[0]
            j = next(j for j in rest if i in outsiders(y, cols[j]))
            b = cols[j]
            cols[u] = y[:i] + (b[i],) + y[i + 1 :]
            cols[j] = b[:i] + (y[i],) + b[i + 1 :]
            good = audit(cols)
            require(good == 5 or len(circuit(cols[j])) >= 3, "parallel repair")
            rounds += 1
            continue
        if forced is None:
            v, w = next((v, w) for v, w in permutations(rest, 2) if works(y, cols[v], cols[w]))
            allow_isolated = d in (3, 4)
        else:
            v = forced
            require(isolated(y, cols[v]), "lost isolation")
            w = next(w for w in rest if w != v and len(outsiders(y, cols[w])) >= 3)
            allow_isolated = False
        forced = None
        picks = (u, v, w)
        triples = [tuple(cols[j][i] for j in picks) for i in V]
        for h in fresh_columns(triples):
            scores = list(map(rank, h))
            if sum(scores) < 14:
                continue
            if min(scores) == 5:
                break
            a = scores.index(4)
            if len(circuit(h[a])) > d:
                break
            if allow_isolated and len(circuit(h[a])) == d:
                hit = [j for j in range(3) if j != a and isolated(h[a], h[j])]
                if hit:
                    forced = picks[hit[0]]
                    break
        else:
            raise AssertionError("no local repair")
        for i, col in zip(picks, h):
            cols[i] = col
        good = audit(cols)
        rounds += 1
        require(rounds - early <= 6, "too many local repair steps")
    require(good == 5 and rounds <= 8, "no partition")
    return cols, initial, early, rounds - early


# fmt: off
# Actual rank-five matroids on 15 entries. A five-set is a basis
# exactly when none of these hyperplane masks contains it.
COUNTERTESTS = (
    (3, 1255, (
        610, 777, 967, 1138, 1305, 1495, 1559, 1586, 1684, 1938, 2594, 2626,
        2656, 3122, 3154, 3184, 3602, 3632, 4740, 5034, 5268, 5562, 5652, 5776,
        5936, 6671, 7199, 7697, 8713, 8968, 9241, 9496, 9780, 10001, 10924, 11452,
        11920, 13156, 13684, 15041, 15569, 17028, 17556, 18169, 20316, 20996, 21120, 21524,
        21648, 23329, 23857, 25127, 25655, 27522, 28050, 30298, 31215,
    )),
    (4, 1040, (
        53, 83, 113, 150, 180, 210, 1043, 1073, 1200, 2070, 2160, 3090,
        3120, 4117, 4304, 5137, 5264, 6164, 6224, 8735, 8741, 8761, 8771, 8801,
        8838, 8868, 8898, 8952, 9731, 9753, 9761, 9784, 9882, 9888, 10758, 10812,
        10842, 10848, 11778, 11808, 12805, 12889, 12956, 12992, 13825, 13952, 14852, 14912,
        15896, 19925, 21878, 22963, 24047, 26460, 27545, 28613, 29498, 30566, 31651,
    )),
    (5, 1185, (
        43, 51, 78, 86, 106, 114, 141, 149, 169, 177, 204, 212,
        1037, 1045, 1065, 1073, 1128, 1136, 2059, 2067, 2122, 2130, 2248, 2256,
        3081, 3089, 3144, 3152, 4110, 4118, 4236, 4244, 4264, 4272, 5132, 5140,
        5160, 5168, 6154, 6162, 6280, 6288, 8735, 8739, 8761, 8774, 8794, 8802,
        8837, 8860, 8865, 8900, 8952, 9733, 9753, 9761, 9784, 9820, 9824, 10755,
        10778, 10818, 10840, 10905, 10944, 11777, 11840, 12806, 12828, 12858, 12932, 12952,
        12960, 13828, 13856, 14850, 14976, 15896, 19886, 19894, 21963, 21971, 22893, 22901,
        24039, 26522, 27452, 28582, 29529, 30659, 31589,
    )),
)


# fmt: on


def verify_local_examples():
    """Show why an unrestricted repair of three arbitrary columns would be false."""
    for d, n, hyperplanes in COUNTERTESTS:
        rank, bases = hyperplane_model(hyperplanes)
        audit_local_assignment(d, rank)
        require(len(bases) == n, "wrong local example base count")
        require(all(rank[row] == 3 for row in ROWS), "bad color class")
        require(B_COL in bases and C_COL in bases and rank[Y_COL] == 4, "bad donor bases")
        require(
            sum(x for x in bits(Y_COL) if rank[Y_COL ^ x] == 4) == (1 << d) - 1, "wrong circuit"
        )
        for t in (1, 2, 3):
            for rows in combinations(ROWS, 3):
                for sub in product(*(list(combinations(bits(r), t)) for r in rows)):
                    require(rank[sum(sum(sub, ()))] > t, "three saturated rows")
        count = isolated = 0
        for cols in PARTITIONS:
            require(not all(v in bases for v in cols), "false obstruction")
            for y in cols:
                if rank[y] != 4 or any(v not in bases for v in cols if v != y):
                    continue
                count += 1
                z = sum(x for x in bits(y) if rank[y ^ x] == 4)
                require(z.bit_count() <= d, "larger local circuit")
                if z.bit_count() < d:
                    continue
                for b in cols:
                    if b == y or any(rank[z | u] < d for u in bits(b)):
                        continue
                    out = [u for u in bits(b) if rank[y | u] == 5]
                    if len(out) == 1 and not any(z & row and row & out[0] for row in ROWS):
                        isolated += 1
        cross = [
            (i, j)
            for i, j in permutations(V, 2)
            if rank[(1 << i) | (1 << j) | (32 << j)] == rank[(1 << i) | (1 << j) | (1024 << i)] == 2
        ]
        expected = {3: (304, 72, []), 4: (240, 0, [(3, 4)]), 5: (300, 0, [(3, 4)])}
        require((count, isolated, cross) == expected[d], "local countertest inventory")
        print(
            f"PASS genuine 15-label obstruction at size {d}, {count} local near solutions",
            flush=True,
        )


def mask_of(items):
    return sum(1 << x for x in set(items))


def small_plane(n, lines):
    triples = {mask_of(t) for t in lines}
    require(
        len(triples) == len(lines)
        and all(t.bit_count() == 3 for t in triples)
        and all((s & t).bit_count() < 2 for s, t in combinations(triples, 2)),
        "bad plane lines",
    )
    return [min(3, s.bit_count()) - int(s in triples) for s in range(1 << n)]


def stress_table(name):
    """The full rank axioms will also be checked independently on each table."""
    if name == "non-Pappus":
        lines = [
            (0, 1, 2),
            (3, 4, 5),
            (0, 4, 6),
            (1, 3, 6),
            (0, 5, 7),
            (2, 3, 7),
            (1, 5, 8),
            (2, 4, 8),
        ]
        r = small_plane(9, lines)
        return [min(5, r[s & 511] + (s >> 9).bit_count()) for s in range(1 << 16)]
    if name == "non-Desargues":
        lines = [
            (0, 1, 6),
            (3, 4, 6),
            (0, 2, 7),
            (3, 5, 7),
            (1, 2, 8),
            (4, 5, 8),
            (0, 3, 9),
            (1, 4, 9),
            (2, 5, 9),
        ]
        r = small_plane(10, lines)
        return [min(5, r[s & 1023] + (s >> 10).bit_count()) for s in range(1 << 17)]
    if name == "expanded Vamos":
        lines = [7, 56, 448, 3584]
        special = [a | b for a, b in combinations(lines, 2) if a | b != 4032]
        r = [
            min(
                sum(min(2, (s & p).bit_count()) for p in lines),
                3 if any(s & u == s for u in special) else 4,
            )
            for s in range(4096)
        ]
        a, b, c, d = lines
        require(
            sum(r[x] for x in (a | b, a | c, a | d, b | c, b | d)) == 15
            and sum(r[x] for x in (a, b, c | d, a | b | c, a | b | d)) == 16,
            "Ingleton test",
        )
        return [min(5, r[s & 4095] + (s >> 12).bit_count()) for s in range(1 << 16)]
    lines = [(i, j, k) for i, j, k in combinations(range(7), 3) if (i + 1) ^ (j + 1) ^ (k + 1) == 0]
    fano = small_plane(7, lines)
    if name == "Fano + non-Fano":
        other = small_plane(7, [t for t in lines if t != (1, 3, 5)])
        require(fano != other, "missing relaxed line")
        r = []
        for s in range(1 << 14):
            a, b = s & 127, (s & 1) | ((s >> 6) & 126)
            glued = min(fano[a] + other[b], fano[a | 1] + other[b | 1] - 1)
            r.append(min(5, glued + (s >> 13).bit_count()))
        return r
    require(name == "dual Fano", "unknown stress table")
    r = [s.bit_count() + fano[s ^ 127] - 3 for s in range(128)]
    for pair in (3, 12, 48):
        r += [min(r[s] + 1, r[s | pair]) for s in range(len(r))]
    return [min(5, r[s & 1023] + (s >> 10).bit_count()) for s in range(1 << 14)]


def check_rank_table(r):
    n = len(r).bit_length() - 1
    require(len(r) == 1 << n and r[0] == 0 and r[-1] == 5, "invalid rank table")
    for s, rank in enumerate(r):
        out = list(bits((len(r) - 1) ^ s))
        for x in out:
            if not rank <= r[s | x] <= rank + 1:
                raise AssertionError("bad rank increment in stress test")
        for x, y in combinations(out, 2):
            if r[s | x] + r[s | y] < rank + r[s | x | y]:
                raise AssertionError("stress table fails submodularity")


def check_stress_table(r, rows):
    check_rank_table(r)
    require(mask_of(sum(rows, ())) == len(r) - 1, "unused label")
    # No three rows in these examples saturate the same proper flat.
    flats = {}
    for row in rows:
        require(r[mask_of(row)] == 5, "dependent row")
        for k in range(1, 5):
            for part in combinations(row, k):
                s = mask_of(part)
                flat = sum(x for x in bits(len(r) - 1) if r[s | x] == k)
                flats[flat] = flats.get(flat, 0) + 1
    require(max(flats.values()) == 2, "wrong saturation profile")


# fmt: off
SIMPLE_H=(61,62,961,962,1084,1984,2108,3008,7411,7951,11627,11927,12709,
          12710,12889,12890,13732,13912,14756,14936,15363,19867,20071,20821,
          20822,21161,21162,21844,22184,22868,23208,23555,24781,24782,25393,
          25394,25804,26416,26828,27440,27651,28673,28674,29692,29696,30720)
PARALLEL_H=(71,376,1877,2894,3427,4103,4408,5909,6926,7459,8795,9334,10349,
            11840,12095,12827,13366,14381,15872,16519,16824,18325,19342,19875,
            20675,20677,20678,22250,23281,23772,25243,25782,26797,28288,29668,
            30153,31186)

# fmt: on


def rank_from_bases(n, bases):
    """Recover every subset rank and check the full rank axioms."""
    require(
        bool(bases) and all(0 <= b < (1 << n) and b.bit_count() == 5 for b in bases),
        "invalid basis family",
    )
    r = [0] * (1 << n)
    for b in bases:
        a = b
        while a:
            r[a] = a.bit_count()
            a = (a - 1) & b
    for s in range(1, len(r)):
        if not r[s]:
            r[s] = max(r[s ^ x] for x in bits(s))
    check_rank_table(r)
    return r


def hyperplane_model(masks):
    bases = {
        sum(t) for t in combinations(bits(32767), 5) if all(sum(t) & h != sum(t) for h in masks)
    }
    r = rank_from_bases(15, bases)
    require(
        set(masks)
        == {s for s in range(32768) if r[s] == 4 and all(r[s | u] == 5 for u in bits(32767 ^ s))},
        "flat list",
    )
    return r, bases


def obstruction(masks):
    r, bases = hyperplane_model(masks)
    triples = tuple((3 * i, 3 * i + 1, 3 * i + 2) for i in V)
    require(all(r[mask_of(t)] == 3 for t in triples), "bad obstruction colors")
    require(
        all(mask_of(t) in bases for t in ((0, 1, 6, 9, 12), (3, 4, 7, 10, 13), (2, 5, 8, 11, 14))),
        "basis partition",
    )
    for p in product([triples[0]], *(list(permutations(t)) for t in triples[1:])):
        require(not all(mask_of(t) in bases for t in zip(*p)), "three-base repair")
    rows = tuple(
        t + next(p for p in combinations(range(15), 2) if r[mask_of(t + p)] == 5) for t in triples
    )
    return r, rows


def vamos():
    a, b, c, d = 3, 12, 48, 192
    special = (a | b, a | c, a | d, b | c, b | d)
    base = [min(4, s.bit_count()) - int(s in special) for s in range(256)]
    r = [min(5, base[s & 255] + (s >> 8).bit_count()) for s in range(1024)]
    check_rank_table(r)
    require(
        sum(r[x] for x in special) == 15
        and sum(r[x] for x in (a, b, c | d, a | b | c, a | b | d)) == 16,
        "Vamos inequality",
    )
    return r, ((0, 1, 2, 4, 8), (2, 3, 5, 7, 9), (0, 2, 4, 6, 8), (1, 3, 5, 7, 9), (4, 5, 6, 7, 8))


def prefix_search(rows, rank, exhaustive):
    """Find a capacity placement. In audit mode also count all placements."""
    a, b, c, d, e = rows
    test = [t for k in range(1, 6) for t in combinations(d + e, k) if rank(t) == k]
    # One five-bit lane per independent set. The guard bit prevents
    # a borrow and the largest pre-subtraction value is 16 + 10.
    guard = sum(16 << (5 * i) for i in range(len(test)))
    threshold = sum((2 * len(t)) << (5 * i) for i, t in enumerate(test))
    # A single construction can stop after its first passing layout.
    # Cache only the triples actually encountered in independent layouts.
    allowed = {f for f in product(a, b, c) if rank(f) == 3}
    score = {}
    valid = passing = 0
    winner = None
    for p, q in product(permutations(b), permutations(c)):
        cols = tuple(zip(a, p, q))
        if not all(t in allowed for t in cols):
            continue
        valid += 1
        for f in cols:
            if f not in score:
                score[f] = sum((rank(f + t) - 3) << (5 * i) for i, t in enumerate(test))
        if (guard + sum(score[t] for t in cols) - threshold) & guard == guard:
            passing += 1
            if winner is None:
                winner = cols
                if not exhaustive:
                    break
    require(winner is not None, "no capacity arrangement")
    require(
        all(sum(rank(f + t) - 3 for f in winner) >= 2 * len(t) for t in test),
        "scalar capacity check",
    )
    # There are only 125 different terminal rank tests, even when the
    # last feasible pair of permutations comes late in the enumeration.
    eligible = [{(x, y) for x, y in product(d, e) if rank(f + (x, y)) == 5} for f in winner]
    for u, v in product(permutations(d), permutations(e)):
        if all((x, y) in allowed_pairs for allowed_pairs, x, y in zip(eligible, u, v)):
            cols = [f + (x, y) for f, x, y in zip(winner, u, v)]
            require(all(rank(t) == 5 for t in cols), "terminal rank mismatch")
            return cols, (valid, passing)
    raise AssertionError("no completion of a capacity arrangement")


def arrange(rows, rank):
    """Return five rainbow bases as columns, preserving the original row order.

    rows contains five bases of five hashable labels. rank(tuple_of_labels)
    must give the rank of the labels in the original matroid.
    """
    rows = tuple(map(tuple, rows))
    require(
        len(rows) == 5 and all(len(t) == 5 and rank(t) == 5 for t in rows),
        "input must consist of five bases",
    )
    # Prefer ranks two and three, then the common-point case,
    # then the common-hyperplane case. An anchor with the least index
    # in a saturated triple must be among the first three rows.
    for size in (2, 3, 1, 4):
        for i in range(3):
            for part in combinations(rows[i], size):
                common = [j for j in V if sum(rank(part + (x,)) == size for x in rows[j]) == size]
                if len(common) >= 3:
                    order = common[:3] + [j for j in V if j not in common[:3]]
                    cols, _ = prefix_search(tuple(rows[j] for j in order), rank, False)
                    return [tuple(t[order.index(j)] for j in V) for t in cols]
    return construct_sparse(rows, rank)[0]


def verify_pressure():
    from collections import Counter

    def audit(name, r, rows, expected):
        def rank(t):
            return r[mask_of(t)]

        def solution(cols):
            require(
                len(cols) == 5 and all(rank(t) == 5 and len(t) == 5 for t in cols),
                "a chosen column is dependent",
            )
            require(
                all(Counter(t) == Counter(col[i] for col in cols) for i, t in enumerate(rows)),
                "rearrangement lost entries",
            )

        solution(arrange(rows, rank))
        totals = [0, 0]
        for t in combinations(V, 3):
            order = list(t) + [i for i in V if i not in t]
            cols, nums = prefix_search(tuple(rows[i] for i in order), rank, True)
            solution([tuple(t[order.index(j)] for j in V) for t in cols])
            for i in (0, 1):
                totals[i] += nums[i]
        require(tuple(totals) == expected, "layout inventory for " + name)
        print(
            f"PASS {name}, {totals[1]:,} full-capacity layouts of {totals[0]:,} independent",
            flush=True,
        )

    audit("simple obstruction", *obstruction(SIMPLE_H), (37244, 14180))
    audit("parallel obstruction", *obstruction(PARALLEL_H), (30258, 19414))
    audit("Vamos", *vamos(), (41172, 26001))
    tests = (
        (
            "non-Pappus",
            (
                (1, 4, 5, 11, 14),
                (0, 6, 8, 9, 15),
                (0, 8, 9, 11, 15),
                (2, 7, 10, 12, 14),
                (3, 7, 10, 12, 13),
            ),
            (81994, 81374),
        ),
        (
            "non-Desargues",
            (
                (1, 6, 9, 10, 16),
                (0, 4, 6, 10, 16),
                (3, 5, 11, 12, 15),
                (5, 7, 13, 14, 15),
                (2, 8, 12, 13, 14),
            ),
            (85946, 85694),
        ),
        (
            "expanded Vamos",
            (
                (1, 6, 7, 11, 13),
                (5, 8, 10, 11, 12),
                (2, 3, 9, 14, 15),
                (2, 3, 9, 14, 15),
                (0, 4, 6, 12, 13),
            ),
            (83708, 79252),
        ),
        (
            "Fano + non-Fano",
            (
                (2, 4, 8, 9, 11),
                (4, 6, 7, 8, 10),
                (2, 3, 11, 12, 13),
                (0, 3, 5, 12, 13),
                (1, 5, 6, 7, 10),
            ),
            (63022, 55181),
        ),
        (
            "dual Fano",
            (
                (1, 2, 4, 7, 10),
                (0, 2, 4, 7, 10),
                (3, 5, 6, 11, 12),
                (5, 6, 9, 12, 13),
                (0, 3, 8, 11, 13),
            ),
            (73068, 70706),
        ),
    )
    count = 0
    for name, rows, expected in tests:
        r = stress_table(name)
        check_stress_table(r, rows)
        audit(name, r, rows, expected)
        for perm in PERMS:
            _, initial, a, b = construct_sparse(
                tuple(rows[i] for i in perm), lambda t: r[mask_of(t)], True
            )
            require(initial >= 2 and a <= 2 and b <= 6, "local procedure bound")
            count += 1
    require(count == 600, "lost stress case")
    print("PASS 600 starts chosen to minimize initial ranks", flush=True)


def verify_reservoir():
    """Uniform triples, a weaker incidence hypothesis, and a paving obstruction."""
    from math import comb

    rainbow = [(1 << a) | (32 << b) | (1024 << c) for a, b, c in product(V, repeat=3)]
    require(len(set(rainbow)) == 125, "rainbow-triple inventory")
    for f in rainbow:
        require(sum(bool(f & t) for t in rainbow) == 61, "intersecting triples")
    # Four triples that extend by any two more labels, and one other
    # independent triple. Every pair of triples spans. For any rank-two
    # quotient witnessing failure the projected loop count is at most one.
    for loops in product(range(3), repeat=5):
        if all(sum(loops) - loops[i] <= 1 for i in range(4)):
            require(sum(loops) <= 1, "more than one projected loop")
    # T=A+B and U=A+C are two distinct triples through a nonloop x.
    # A third such triple Z disjoint from A and extending independently
    # by A would contradict the rank inequalities.
    A, B, C, Z, x = 1, 2, 4, 8, 16
    for t in (1, 2):
        conditions = [
            (A, t),
            (A | B, 3),
            (A | C, 3),
            (A | B | C, 6 - t),
            (x, 1),
            (A | B | x, 3),
            (A | C | x, 3),
            (Z, 3),
            (A | Z, t + 3),
            (Z | x, 3),
        ]
        require(
            rank_intervals((t, 3 - t, 3 - t, 3, 1), 5, conditions) is None,
            "intersecting point witnesses",
        )
    require(14400 - 49 * 576 // 2 == 288 and 288 - 4 * 10 - comb(10, 3) == 128, "prefix estimate")
    require(
        14400 - 10 - comb(10, 3) == 14270 and 14400 - 45 - comb(45, 3) == 165, "reservoir estimate"
    )

    # Three cyclic groups of order five, acting on the values of a
    # permutation. Index the 24 cosets for each group canonically.
    names = []
    subgroups = []
    for cycle in ((0, 1, 2, 3, 4), (0, 1, 2, 4, 3), (0, 1, 3, 2, 4)):
        group = {tuple(cycle[(cycle.index(i) + shift) % 5] for i in V) for shift in V}
        require(
            len(group) == 5 and all(group & g == {tuple(V)} for g in subgroups),
            "group intersection",
        )
        subgroups.append(group)
        reps = {p: min(tuple(a[i] for i in p) for a in group) for p in PERMS}
        cosets = sorted(set(reps.values()))
        require(len(cosets) == 24, "coset count")
        names.append({p: cosets.index(reps[p]) for p in PERMS})
    # For each future label keep track of the original triples already
    # used with it. For each pair of future labels keep the owning layout.
    seen = [set() for _ in range(1728)]
    pairs = set()
    distinct_layouts = set()
    counts = {f: 0 for f in rainbow}
    for p, q in product(PERMS, repeat=2):
        layout = tuple((1 << i) | (32 << p[i]) | (1024 << q[i]) for i in V)
        require(all(a & b == 0 for a, b in combinations(layout, 2)), "overlap within one layout")
        distinct_layouts.add(layout)
        for f in layout:
            counts[f] += 1
        future = tuple(576 * j + 24 * name[p] + name[q] for j, name in enumerate(names))
        for w in future:
            require(seen[w].isdisjoint(layout), "shared initial triple and future label")
            seen[w].update(layout)
        for pair in combinations(future, 2):
            require(pair not in pairs, "shared pair of future labels")
            pairs.add(pair)
    require(len(distinct_layouts) == 14400 and set(counts.values()) == {576}, "layout enumeration")
    require(all(t == set(rainbow) for t in seen) and len(pairs) == 43200, "missing incidence")
    require(5 * (4 - 3) < 2 * 3 and len(seen) == 3 * 576, "paving obstruction")
    print(
        "PASS capacity counts, at least 14,270 layouts for uniform prefixes and 128 under the weaker hypothesis",
        flush=True,
    )
    print("PASS 1,743-element obstruction, 14,400 layouts and 72,000 blocks", flush=True)


def evaluate(g, values):
    """Test controls only. Evaluate an acyclic gate circuit in creation order."""
    values = {1: True, **values}

    def true(x):
        return values[abs(x)] == (x > 0)

    for args, output in g.gates.items():
        require(output not in values, "multiply defined gate")
        values[output] = any(true(x) for x in args)
    require(set(values) == set(range(1, g.n + 1)), "incomplete control assignment")
    return true


def audit_gates():
    # Exhaust all ten-bit vectors, including repeated uses of gates
    # inside the prefix comparisons and in several threshold counters.
    g = Formula()
    x = [g.fresh() for _ in range(10)]
    counters = [count_bit(g, x, j) for j in range(11)]
    for v in product((False, True), repeat=10):
        true = evaluate(g, dict(zip(x, v)))
        require(all(true(z) == (sum(v) >= j) for j, z in enumerate(counters)), "count circuit")
        require(all(any(map(true, c)) for c in g.clauses), "counter clauses")
    h = Formula()
    a = [h.fresh() for _ in V]
    b = [h.fresh() for _ in V]
    compare_lex(h, a, b)
    for u, v in product(product((False, True), repeat=5), repeat=2):
        true = evaluate(h, dict(zip(a + b, u + v)))
        require(all(any(map(true, c)) for c in h.clauses) == (u <= v), "lex comparator")
    print("PASS counter and lexicographic truth tables", flush=True)


def audit_local_assignment(d, rank):
    # All unstrengthened local conditions really can hold at once.
    # Check every axiom on an actual 15-element obstruction.
    g, ind = repair_problem(d)
    values = {}
    for size in range(1, 6):
        for group in combinations(bits(32767), size):
            s = sum(group)
            atom = ind(s)
            independent = rank[s] == size
            if atom == 1:
                require(independent, "false constant in local encoding")
            else:
                require(atom > 1 and atom not in values, "shared independence variable")
                values[atom] = independent
    true = evaluate(g, values)
    require(all(any(map(true, c)) for c in g.clauses), "rejected obstruction before donor choice")


def rank_intervals(weights, rank, facts):
    """Propagate necessary rank bounds for unions of a few labelled blocks.

    Each block has rank at most its weight. Blocks may overlap. The union
    corresponding to the common labels is contained in the intersection,
    which is all the submodular calculation needs.
    """
    n = 1 << len(weights)
    lo = [0] * n
    hi = [min(rank, sum(w for i, w in enumerate(weights) if x & 1 << i)) for x in range(n)]
    for s, k in facts:
        lo[s] = max(lo[s], k)
        hi[s] = min(hi[s], k)
    while True:
        orig = lo + hi
        for a, b in combinations(range(n), 2):
            c, d = a | b, a & b
            if d == a:
                lo[b] = max(lo[b], lo[a])
                hi[a] = min(hi[a], hi[b])
            else:
                # r(a)+r(b) >= r(c)+r(d)
                lo[a] = max(lo[a], lo[c] + lo[d] - hi[b])
                lo[b] = max(lo[b], lo[c] + lo[d] - hi[a])
                hi[c] = min(hi[c], hi[a] + hi[b] - lo[d])
                hi[d] = min(hi[d], hi[a] + hi[b] - lo[c])
        if any(a > b for a, b in zip(lo, hi)):
            return None
        if orig == lo + hi:
            return lo, hi


def audit_incidence():
    # A rank-two quotient sending each T to a direction. The ambient
    # rank here is four for contraction inside N and five for an outside X.
    P, Q, X, a, w = 1, 2, 4, 8, 16
    for outside in (False, True):
        h = 3 + int(outside)
        u = h - 1
        facts = [(P, 3), (Q, 3), (P | Q, 4), (X, u), (P | Q | X, h + 1), (P | X, h), (Q | X, h)]
        if outside:
            # An arbitrary w in cl(X) outside cl(P+Q).
            facts.extend([(P | Q | w, 5), (X | w, u)])

        def test(*extra):
            return rank_intervals((3, 3, u, 1, 1), h + 1, facts + list(extra))

        base = test()
        require(base is not None, "inconsistent incidence hypotheses")
        within = (P | Q | a, 4)
        for t in (P, Q):
            # For a in N, membership in cl(t) equals membership in cl(t+X).
            require(test(within, (t | a, 4), (t | X | a, h)) is None, "false projected direction")
            require(
                test(within, (t | a, 3), (t | X | a, h + 1)) is None, "lost projected direction"
            )
            require(test(within, (t | a, 4), (X | a, u)) is None, "loop outside intersection")
        require(test((P | a, 3), (Q | a, 3), (X | a, u + 1)) is None, "nonloop in intersection")
        if outside:
            # This time a may be anywhere, including outside cl(P+Q).
            # The two hyperplanes t+w determine cl(X) as their intersection.
            lo, hi = base
            for t in (P, Q):
                require(lo[t | w] == hi[t | w | X] == 4, "ambiguous outside hyperplane")
            require(
                test((P | w | a, h), (Q | w | a, h), (X | a, u + 1)) is None,
                "ambiguous blocking flat",
            )
    print("PASS both types of projected directions, loops and outside blocking flats", flush=True)


def unit_conflict(clauses, assumption):
    """Direct unit propagation for small structural cross-checks."""
    true = {assumption}
    while True:
        before = len(true)
        for clause in clauses:
            unassigned = 0
            for x in clause:
                if x in true:
                    break
                if -x not in true:
                    if unassigned:
                        break
                    unassigned = x
            else:
                if not unassigned:
                    return True
                true.add(unassigned)
        if before == len(true):
            return False


def audit_repeat():
    # Ten labels plus an arbitrary extra point x. In the line case
    # L is spanned by d1,x. Neither x nor L is presumed representable.
    for line in (False, True):
        g = Formula()
        ge = rank_table(g, 11, 5, (31, 992, 1024))
        x = 1 << 10
        d = [1 << i for i in V]
        c = [32 << i for i in V]
        f = [d[i] | d[(i + 1) % 5] | c[(i + 2) % 5] for i in V]
        for i in V:
            g.add(ge((31 ^ d[i]) | c[i], 5))
        if line:
            flat = d[1] | x
            g.add(ge(flat, 2))
            for i in V:
                g.add(-ge(flat | f[i], 4 if i < 2 else 5))
        else:
            for i in range(4):
                g.add(-ge(x | f[i], 4))
        conclusions = [-ge(f[0] | f[1], 5), -ge(f[1] | f[2], 5)] + [
            ge((31 ^ d[i]) | c[j], 5) for i, j in [(3, 2), (4, 2), (4, 3), (0, 3), (0, 4)]
        ]
        require(not unit_conflict(g.clauses, 1), "degenerate repeat control")
        for z in conclusions:
            require(unit_conflict(g.clauses, -z), "missing repeated-row implication")
    print("PASS all 14 point and line implications for repeated rows", flush=True)


def audit_positive_local():
    """Evaluate every clause on real positive instances with known ranks.

    Boolean rejection counts must equal the number of forbidden successes
    computed independently by directly redistributing the underlying labels.
    """
    y, b, c = 31, 992, 31744
    total = exposed = 0
    ordered = [[(0, 5, 10)]] + [list(permutations((i, i + 5, i + 10))) for i in range(1, 5)]
    direct = [tuple(mask_of(t) for t in zip(*rows)) for rows in product(*ordered)]
    require(len(direct) == len(set(direct)) == 1296, "direct rearrangement count")

    def circuit(s):
        return sum(x for x in bits(s) if ranks[s ^ x] == 4)

    for kind, d in (
        ("different", 4),
        ("same", 5),
        ("isolated", 3),
        ("isolated", 4),
        ("two", 3),
        ("two", 4),
        ("two", 5),
        ("many", 3),
        ("many", 4),
        ("many", 5),
    ):
        # Most examples have one circuit T in a prescribed hyperplane H.
        # The two-defect examples have either a second separate circuit
        # or one common uniform hyperplane.
        t = (1 << d) - 1
        h = y
        if kind == "same":
            h = y | c
        if kind == "isolated":
            h = y | (b ^ (32 << d))
        if kind == "two":
            h = y | (b ^ (32 << 0) ^ (32 << 1)) | (c ^ (1024 << 2) ^ (1024 << 4))
        ranks = []
        for s in range(32768):
            if kind == "different":
                z = 7 << 10
                value = s.bit_count() - int(s & t == t) - int(s & z == z)
            else:
                value = (s & ~h).bit_count() + min(4, (s & h).bit_count() - int(s & t == t))
            ranks.append(min(5, value))
        check_rank_table(ranks)
        if kind in ("different", "same"):
            g = two_defects()
        elif kind == "isolated":
            g = isolated_donor(d)
        else:
            g = repair(d)
        values = {}
        for mask, atom in g.local_atoms.items():
            value = ranks[mask] == mask.bit_count()
            if atom == 1:
                require(value, "invalid positive control constant")
            else:
                require(atom not in values, "duplicate local variable")
                values[atom] = value
        truth = evaluate(g, values)
        observed = sum(not any(map(truth, clause)) for clause in g.clauses)
        expected = 0
        for cols in direct:
            if kind not in ("different", "same") and all(ranks[v] == 5 for v in cols):
                # The full partition and, at d<5, each possible better column.
                expected += 1 if d == 5 else 4
                continue
            for v in cols:
                if any(ranks[z] != 5 for z in cols if z != v):
                    continue
                if kind in ("different", "same"):
                    expected += circuit(v).bit_count()
                    continue
                if ranks[v] != 4:
                    continue
                new = circuit(v)
                size = new.bit_count()
                expected += int(size > d)
                if kind == "isolated" or size != d or d == 5:
                    continue
                for other in cols:
                    if other == v or any(ranks[new | u] < d for u in bits(other)):
                        continue
                    out = [u.bit_length() - 1 for u in bits(other) if ranks[v | u] == 5]
                    if len(out) == 1 and all(
                        (x.bit_length() - 1) % 5 != out[0] % 5 for x in bits(new)
                    ):
                        expected += 1
                        exposed += 1
        require(observed == expected > 0, f"extra or missing exclusion on {kind} {d}")
        total += observed
        del g
    require((total, exposed) == (57022, 16), "positive exposure inventory")
    print(
        f"PASS ten true rank tables with {total:,} independently counted local exclusions",
        flush=True,
    )


def audit_positive_residual():
    """Tight projections of parallel bases and truncations of a uniform matroid."""
    tested = []
    for case, p, q in factor_pairs():
        if p != q and case != 164:
            continue
        tested.append(case)
        uniform = p != q
        if uniform:

            def arcs(p):
                return {frozenset((i, j)) for i, j in enumerate(p)}

            require(arcs(p).isdisjoint(arcs(q)), "used a nonminimal overlap")
        g, _ = residual(p, q)
        ok, independent, history = g.residual_atoms
        values = {}

        def credit(atom, value):
            if atom == 1:
                require(value, "false residual constant")
            else:
                require(atom > 1 and atom not in values, "duplicate residual variable")
                values[atom] = value

        # One example is uniform. In the others the quotient at slot j
        # sees just directions j and p[j].
        def projected(j, s):
            if uniform:
                return min(2, s.bit_count())
            return ((s | (s >> 5)) & ((1 << j) | (1 << p[j]))).bit_count()

        for (j, s), atom in ok.items():
            credit(atom, projected(j, s) == s.bit_count())
        for s, atom in independent.items():
            credit(atom, uniform or (s & (s >> 5)) == 0)
            base = s.bit_count() if uniform else ((s | (s >> 5)) & 31).bit_count()
            require(
                sum(projected(j, s) for j in V) >= 2 * base,
                "loss of capacity",
            )
        reachable = {(0, 0)}
        for j in range(4):
            reachable = {
                (a | 1 << x, b | 1 << z)
                for a, b in reachable
                for x, z in (product(V, repeat=2) if uniform else ((j, p[j]), (p[j], j)))
                if not a >> x & 1 and not b >> z & 1
            }
            for state, atom in history[j].items():
                credit(atom, state in reachable)
        truth = evaluate(g, values)
        observed = sum(not any(map(truth, clause)) for clause in g.clauses)
        expected = sum(projected(4, (31 ^ a) | ((31 ^ b) << 5)) == 2 for a, b in reachable)
        require(observed == expected == (25 if uniform else 2), "wrong final obstruction count")
    require(tested == [133, 164, 227], "residual control inventory")
    print("PASS capacity, symmetries and reachability on cases 133, 164 and 227", flush=True)


def verify_audit():
    audit_gates()
    audit_incidence()
    audit_repeat()
    audit_positive_residual()
    audit_positive_local()
    verify_local_examples()
    verify_pressure()
    verify_special_inputs()
    verify_reservoir()


def verify_special_inputs():
    """Drive the constructive procedure through each shared-flat branch."""
    from collections import Counter

    def solved(rows, rank):
        cols = arrange(rows, rank)
        require(
            len(cols) == 5 and all(len(c) == rank(c) == 5 for c in cols),
            "dependent column on a special input",
        )
        require(
            all(Counter(t) == Counter(c[i] for c in cols) for i, t in enumerate(rows)),
            "lost an occurrence on a special input",
        )

    # A uniform rank-s flat on the first s labels of three rows, with
    # every other point free, truncated to rank five. Distinct labels.
    for s in range(1, 5):
        rows = tuple(tuple(5 * i + j for j in V) for i in V)
        flat = {5 * i + j for i in range(3) for j in range(s)}

        def rank(t):
            a = set(t)
            return min(5, min(s, len(a & flat)) + len(a - flat))

        # In this construction the only positive-rank proper flat
        # saturated by three rows is the indicated one.
        saturated = set()
        for row in rows:
            for k in range(1, 5):
                for part in combinations(row, k):
                    closure = frozenset(i for i in range(25) if rank(part + (i,)) == k)
                    if sum(len(closure.intersection(t)) == k for t in rows) >= 3:
                        saturated.add(closure)
        require(saturated == {frozenset(flat)}, "special flat normalization")
        solved(rows, rank)

    # All rows are the same basis on five names. In the second copy
    # of the test 25 distinct labels instead carry the same five directions.
    solved((tuple(V),) * 5, lambda t: len(set(t)))
    solved(tuple(tuple(5 * i + j for j in V) for i in V), lambda t: len({x % 5 for x in t}))
    print("PASS all four saturation ranks, identical bases and parallel copies", flush=True)


def verify_universal_quotients():
    """Check all allowable increments in the extension realizing a quotient."""
    for loss in range(6):

        def lift(a, q, j):
            return min(a + j, q + loss)

        for a, q, j in product(range(6), range(6 - loss), range(loss + 1)):
            if not 0 <= a - q <= loss:
                continue
            require(lift(a, q, 0) == a and lift(a, q, loss) == q + loss, "failed lift boundary")
            for da, dq, dj in ((1, 1, 0), (1, 0, 0), (0, 0, 0), (0, 0, 1)):
                if a + da > 5 or q + dq > 5 - loss or j + dj > loss or a + da - q - dq > loss:
                    continue
                gain = lift(a + da, q + dq, j + dj) - lift(a, q, j)
                require(0 <= gain <= 1, "bad lift increment")
                for b, t, i in product(range(a, 6), range(q, 6 - loss), range(j, loss + 1)):
                    if not a - q <= b - t <= loss:
                        continue
                    for db, dt in ((1, 1), (1, 0), (0, 0)):
                        if db > da or dt > dq or b + db > 5 or t + dt > 5 - loss or i + dj > loss:
                            continue
                        require(
                            lift(b + db, t + dt, i + dj) - lift(b, t, i) <= gain,
                            "bad lifted diminishing return",
                        )
    print("PASS quotient realizations for all six possible rank losses", flush=True)


def verify_abstract_point():
    """One abstract point suffices for a uniform prefix. Zero do not."""
    triples = [7 << (3 * i) for i in V]
    u, v, x = 1, 2, 1 << 15
    marked = triples[:3] + [triples[3] | u, triples[4] | v]
    model = []
    for s in range(1 << 16):
        a = s & (x - 1)
        extra = int(bool(s & x) and not any(a & b == b for b in marked))
        model.append(min(5, a.bit_count() + extra))
    check_rank_table(model)
    require(
        all(model[f | x] == (3 if i < 3 else 4) for i, f in enumerate(triples)),
        "wrong point incidence",
    )
    require(model[triples[3] | x | u] == model[triples[4] | x | v] == 4, "missing exchange")
    require(model[triples[2] | u | v] == 5, "missing spanning set")
    # Any two triples jointly span. These numerical inequalities single
    # out exactly the two kinds of possible deficient quotient.
    bad = set()
    for k in range(6):
        for scores in product(range(max(0, k - 2), min(3, k) + 1), repeat=5):
            if sum(scores) >= 3 * k or any(a + b < k for a, b in combinations(scores, 2)):
                continue
            bad.add((k, tuple(sorted(scores))))
            require(min(a + b for a, b in combinations(scores[:3], 2)) == k, "point may survive")
            if k == 4:
                require(any(scores[i] < model[triples[i] | x] - 1 for i in V), "rank-four test")
            else:
                require(k == 2 and scores == (1,) * 5, "unexpected small quotient")
    require(
        bad == {(2, (1, 1, 1, 1, 1)), (4, (2, 2, 2, 2, 2)), (4, (2, 2, 2, 2, 3))},
        "quotient profiles",
    )
    # Explicit extension failing before any point was adjoined. Its
    # last three labels form the private set used in two identical bases.
    extra = 7 << 15
    ranks = []
    for s in range(1 << 18):
        a = s & (x - 1)
        q = min(2, sum(bool(a & f) for f in triples))
        ranks.append(min(min(5, a.bit_count()) + (s & extra).bit_count(), 3 + q))
    check_rank_table(ranks)
    require(ranks[extra] == 3 and all(ranks[extra | f] == 4 for f in triples), "unmarked blocker")
    require(ranks[extra | 1 | 8] == 5, "no adverse repeated basis")
    print(
        "PASS the 16-element protection and 18-element obstruction for uniform triples", flush=True
    )


def verify_projective_sharpness():
    """Integer incidence checks for an explicit rational representation."""
    from math import prod

    def vand(rows):
        return prod(b - a for a, b in combinations(rows, 2))

    def moments(x, p):
        # Dot products with the coefficient lists of P(z) and zP(z),
        # where P(z) has the three parameters of p as roots.
        a, b, c = p
        d = a * b + b * c + c * a
        e = a + b + c
        f = a * b * c
        return (x[3] - e * x[2] + d * x[1] - f * x[0], x[4] - e * x[3] + d * x[2] - f * x[1])

    ts = tuple((1 << i) + i for i in range(15))
    points = {}
    require(len(set(ts)) == 15, "duplicate parameter")
    groups = [ts[i : i + 5] for i in (0, 5, 10)]
    pairs = triples = tests = 0
    for A, B in combinations(product(*groups), 2):
        if not set(A).isdisjoint(B):
            continue
        pairs += 1
        L = A + B
        signed = [(-1) ** i * vand(L[:i] + L[i + 1 :]) for i in range(6)]
        x = [sum(c * a**k for a, c in zip(A, signed)) for k in range(5)]
        require(any(x) and moments(x, A) == moments(x, B) == (0, 0), "missing intersection")
        require(
            all(sum(c * a**k for a, c in zip(B, signed[3:])) == -x[k] for k in range(5)),
            "bad signed minors",
        )
        points[A, B] = x
        for H in product(*([t for t in group if t not in L] for group in groups)):
            triples += 1
            r, s = moments(x, H)
            for u in ts:
                if u not in H:
                    tests += 1
                    require(s != u * r, "unwanted fourth point in the span")
    require((pairs, triples, tests) == (4000, 108000, 1296000), "missing projective tests")
    print(
        "PASS one projective point is insufficient, 1,296,000 integer incidence tests", flush=True
    )
    successes = 0
    for p, q in product(permutations(groups[1]), permutations(groups[2])):
        f = list(zip(groups[0], p, q))
        for i, j, k, ell, m in PATTERNS:
            a, b = moments(points[f[j], f[k]], f[i])
            c, d = moments(points[f[ell], f[m]], f[i])
            require(a * d != b * c, "uncertified pair of points")
            successes += 1
    require(successes == 216000, "missing two-point tests")
    print("PASS two projective points suffice in every one of 216,000 patterns", flush=True)


def verify_all():
    CERTIFIED.clear()
    test_checker()
    verify_residual_lemma()
    verify_small_split()
    verify_four_schedule()
    verify_early_steps()
    verify_repair()
    require(len(CERTIFIED) == 19 and sum(CERTIFIED.values()) == 1010619, "main proof inventory")
    print("PASS rank-five theorem, 19 proofs and 1,010,619 derived clauses", flush=True)
    verify_audit()
    verify_two_rows()
    verify_three_rows()
    verify_lift()
    verify_high_girth()
    verify_repeat()
    verify_linear()
    verify_universal_quotients()
    verify_abstract_point()
    verify_projective_sharpness()
    require(len(CERTIFIED) == 24 and sum(CERTIFIED.values()) == 1057490, "full proof inventory")
    print("PASS all checks, 24 proofs and 1,057,490 derived clauses", flush=True)


def main():
    import os
    import shutil
    import subprocess
    import sys
    import tempfile

    global ORDERED
    compiler = shutil.which("c++") or shutil.which("clang++") or shutil.which("g++")
    require(sys.argv[1:] in ([], ["--python"]), "usage: verify_r2.py [--python]")
    if not compiler or sys.argv[1:]:
        print("Using the Python ordered RUP checker", flush=True)
        verify_all()
    else:
        with tempfile.TemporaryDirectory(dir=ROOT) as td:
            ORDERED = Path(td) / "ordered"
            env = dict(os.environ, TMPDIR=td, CLANG_MODULE_CACHE_PATH=td, HOME=td)
            subprocess.run(
                [
                    compiler,
                    "-std=c++17",
                    "-O3",
                    ROOT / "proofs_r2/check_ordered.cpp",
                    "-o",
                    ORDERED,
                ],
                env=env,
                check=True,
            )
            print("Using the C++17 ordered RUP checker", flush=True)
            verify_all()
        ORDERED = None


if __name__ == "__main__":
    main()
