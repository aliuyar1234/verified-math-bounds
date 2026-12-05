"""Exact finite certificates for R1_REPORT.md. Run with python3 -B verify_r1.py."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial
from random import Random


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def positive(x):
    return max(0, x)


def kernel(a, j):
    return sum(positive(a - i) for i in range(j + 1)) / Q(j + 1)


def binom_mean(k, q, g):
    return sum(comb(k, i) * q**i * (1 - q) ** (k - i) * g(i) for i in range(k + 1))


@lru_cache(None)
def transformed(a, k, q):
    """Short exact formula for the binomial mean of the ordering kernel."""
    if q == 1:
        return kernel(a, k)
    t = int(a)
    tail = (t + 1) * (a - Q(t, 2))
    ans = tail * (1 - (1 - q) ** (k + 1)) / ((k + 1) * q)
    mass = (1 - q) ** k
    for i in range(min(t, k + 1)):
        ans += (a - Q(i, 2) - tail / (i + 1)) * mass
        mass *= Q(k - i, i + 1) * q / (1 - q)
    return ans


def degree_bonus(a, b, p, host_degree):
    if p == 1:
        return positive(b - a * host_degree)
    last = min(host_degree, (b / a).__ceil__() - 1)
    return sum(
        positive(b - a * i) * comb(host_degree, i) * p**i * (1 - p) ** (host_degree - i)
        for i in range(last + 1)
    )


def ordering(line, p, k, host_degree):
    a, b = line
    require(0 < p <= 1 and k >= 0 and host_degree >= 0, "ordering domain")
    f = transformed(a, k, p * p)
    s = f - transformed(a, k + 1, p * p)
    h = degree_bonus(a, b, p, host_degree)
    u = h - degree_bonus(a, b, p, host_degree + 1)
    require(s > 0 and u >= 0, "secant signs")
    return (
        Q(k, 2) + f / (2 * s) - u / (p * s),
        (b - h - host_degree * u) / (2 * p * s),
    )


def replay(line, r, cap, p):
    a, b = line
    require(0 < p <= 1 and 0 <= a <= r, "replay domain")
    bonus = (r - a) * p ** (2 * r - 2)
    return a / p**2 + bonus, b / p**3 + cap * bonus


def lattice(line, t, q=1):
    a, b = line
    require((q * a).denominator == 1 and q >= 1 and 0 <= t <= 1, "lattice domain")
    theta = (q * b) % 1
    loss = 4 * t - 1 + (1 - t) ** 4
    denom = 1 - 4 * theta * t + loss
    require(denom > 0, "vertex deletion denominator")
    return (
        a * (1 - 2 * theta * t) / denom,
        (b - theta * t * (b + (1 - theta) / q)) / denom,
    )


def root_line(a, b):
    return Q(a), Q(b)


def cut(line):
    a, b = line
    return 2 * a, 4 * b


def cubic(line, d):
    a, b = line
    require(a > 0 and b > 0, "positive line")
    z = min(d, 3 * b / (2 * a))
    require(a * z > b, "positive cubic")
    return (a * z - b) / z**3


old = dict(
    odd=Q(243, 4),
    star=Q(1323, 32),
    pair=Q(2187, 64),
    bi=Q(16875, 1024),
    ang=Q(289, 16),
    tri=Q(81, 4),
    sq=Q(114075, 6272),
    gi=Q(11163, 800),
)
star = replay(root_line(1, 3), 2, Q(4), Q(1))
pair = root_line(4, 18)
ang = lattice(root_line(3, "8.5"), Q(1, 200))
bi0 = replay(root_line(3, "8.5"), 4, Q(4), Q(1))
bi = lattice(bi0, Q(1, 300))
sq = lattice(root_line(2, "65/14"), Q(1, 120))
gi = lattice(root_line(2, "61/15"), Q(1, 400))
tri0 = root_line(2, 5)


def tri(r):
    return replay(tri0, 3, Q(4), Q(r))


sq3 = replay(sq, 3, Q("3.929"), Q("0.78"))
gi3 = replay(gi, 3, Q("3.597"), Q("0.79"))


# Each row: class, density, certified denominator, base, sampling probability,
# conflict degree on the secant, host degree on the secant, fair-cut transfer.
def row(name, d, D, line, p=None, k=0, host_degree=0, fair_cut=False):
    if p is not None:
        line = ordering(line, Q(p), k, host_degree)
    if fair_cut:
        line = cut(line)
    d, D = Q(d), Q(D)
    require(cubic(line, d) >= 1 / D, (name, d, D, "cubic failed"))
    return (name, d, D)


def certificates():
    odd_seed, B = root_line(1, 3), root_line(1, 2)
    rows = [
        row("odd", 5, "60.74999", odd_seed, ".9", 0, 9),
        row("odd", 6, 54, B, fair_cut=True),
        row("odd", 10, "45.54", B, ".647", 2, 9, True),
        row("odd", 20, "40.64", B, ".341", 9, 19, True),
        row("odd", 50, "39.29", B, ".1377", 63, 49, True),
        row("odd", 100, "39.065", B, ".06881", 255, 99, True),
        row("odd-uncut", 10, "48.03", odd_seed, ".503", 4, 19),
        row("odd-uncut", 100, "44.182", odd_seed, ".05244", 452, 199),
        row("star", 7, "40.11", star, ".767", 2, 13),
        row("star", 10, "38.26", star, ".5564", 5, 19),
        row("star", 100, "36.196", star, ".05767", 552, 199),
        row("pair", 9, "33.983", pair, ".756", 4, 18),
        row("pair", 10, "33.811", pair, ".685", 5, 19),
        row("pair", 100, "32.693", pair, ".07083", 611, 199),
        row("ang", "4.25", "18.060", ang),
        row("ang", "5.6", "17.851", ang, ".7702", 3, 11),
        row("ang", 10, "17.168", ang, ".4463", 11, 20),
        row("ang", 100, "16.749", ang, ".04513", 1194, 199),
        row("bi", "75/16", "16.4784", bi),
        row("bi", "5.7", "16.4782", bi, ".82364", 0, 11),
        row("bi", 10, "16.036", bi, ".4842", 12, 20),
        row("bi", 11, "15.99", bi, ".44126", 15, 21),
        row("bi", 100, "15.723", bi, ".048974", 1272, 199),
        row("tri", "4.5", "19.879", tri(".87")),
        row("tri", 6, "19.594", tri(".86"), ".783", 3, 12),
        row("tri", 10, "18.928", tri(".87"), ".4823", 10, 20),
        row("tri-replay", 100, "18.450", tri(".87"), ".04893", 1084, 199),
        row("tri", 100, "18.369", tri0, ".040693", 1088, 199),
        row("sq", "195/56", "18.181", sq),
        row("sq", "3.926", "18.179", sq, ".8912", 0, 7),
        row("sq", "4.6", "17.420", sq3),
        row("sq", "5.5", "17.177", sq, ".6626", 3, 11),
        row("sq", 10, "16.277", sq, ".376", 12, 20),
        row("sq", 100, "15.797", sq, ".03780", 1266, 199),
        row("gi", "61/20", "13.95321", gi),
        row("gi", "3.596", "13.95182", gi, ".8478", 1, 7),
        row("gi", "4.2", "13.465", gi, ".7448", 2, 8),
        row("gi", "4.48", "13.421", gi, ".6998", 2, 8),
        row("gi", 5, "13.138", gi, ".63605", 3, 10),
        row("gi", 10, "12.401", gi, ".32762", 16, 20),
        row("gi", 100, "12.085", gi, ".032752", 1655, 199),
    ]
    return rows


def analytic_and_density(rows):
    # Larger short-cycle planar caps in the two published 2-planar theorems.
    require(Q("3.929") ** 3 >= Q(190125, 3136), "square replay cap")
    require(Q("3.597") ** 3 >= Q(11163, 240), "girth replay cap")
    seeds = [
        (1, 3),
        (2, 7),
        (4, 18),
        (4, "12.5"),
        (3, "8.5"),
        (3, 9),
        (2, "65/14"),
        (2, "61/15"),
    ]
    ds = ["4.5", "5.25", "6.75", "75/16", "4.25", "4.5", "195/56", "61/20"]
    for (a, b), d, key in zip(seeds, ds, old):
        a, b = root_line(a, b)
        require(3 * b / (2 * a) == Q(d) and 27 * b * b / (4 * a**3) == old[key], key)
    require(star == root_line(2, 7) and bi0 == root_line(4, "12.5"), "endpoint replay")
    lam = Q(5, 4)
    exp_lower = sum(lam**i / factorial(i) for i in range(16))
    cw = (1 - 1 / exp_lower) ** 2 / (18 * lam)
    require(cw > 1 / Q("44.198") and Q(9, 8) * cw > 1 / Q("39.288"), "closed form")
    # Magnitude and direction of the lattice perturbations.
    for original, improved in [
        (root_line(3, "8.5"), ang),
        (bi0, bi),
        (root_line(2, "65/14"), sq),
        (root_line(2, "61/15"), gi),
    ]:
        a, b = original
        d = 3 * b / (2 * a)
        require(cubic(improved, d) > cubic(original, d), "same-threshold lattice")
    for a, b, q in [(Q(4), Q("12.5"), 1), (Q(5, 2), Q(13, 3), 2), (Q(1), Q(3), 1)]:
        theta = (q * b) % 1
        for j in range(-30, 31):
            g = (j + theta) / q
            require(
                positive(g) >= theta * g + theta * (1 - theta) / q, "lattice support"
            )
    den = {(key, d): D for key, d, D in rows}
    for key, d in [("bi", "5.7"), ("tri", "6"), ("sq", "5.5"), ("gi", "5")]:
        d = Q(d)
        D = den[key, d]
        require(d * d <= 2 * D and D < old[key], ("all k >= 4", key))
        Dh = den[key, Q(100)]
        first = (2 * Q(100) ** 2 / Dh).__ceil__()
        require((first - 1) * Dh < 20000 <= first * Dh, "large k threshold")
        print("density", key, "sqrt(k*" + str(D / 2) + ") n; high row from k =", first)
    for key, d, u, bound in [
        ("sq", "3.926", "10/3", "3.92781"),
        ("gi", "3.596", "10/3", "3.59614"),
        ("gi", "4.48", "33/5", "4.48"),
        ("gi", "4.2", "11/2", "4.2"),
    ]:
        d, u, bound = map(Q, (d, u, bound))
        D = den[key, d]
        require(
            d <= bound and u * D <= bound**3 and bound**3 < u * old[key],
            ("small cap", key, bound),
        )
    # A globally valid affine line A m-B n and cr <= u n imply (B+u)/A.
    for key, line, u, cap, z in [
        ("tri", tri(".849"), "33/5", "5.0774", ".9191"),
        ("tri", tri(".849"), "11/2", "4.778", ".9767"),
        ("sq", sq3, "33/5", "4.8624", ".9512"),
        ("sq", sq3, "11/2", "4.577", "1"),
    ]:
        a, b = line
        u, cap, z = map(Q, (u, cap, z))
        require(
            (u * z * z + b / z) / a <= cap and cap**3 < u * old[key],
            ("affine cap", key, cap),
        )
    for key, u, radicand in [
        ("tri", "33/5", "2673/20"),
        ("tri", "11/2", "891/8"),
        ("sq", "10/3", "190125/3136"),
        ("sq", "33/5", "3764475/31360"),
        ("sq", "11/2", "1254825/12544"),
        ("gi", "10/3", "11163/240"),
        ("gi", "33/5", "368379/4000"),
        ("gi", "11/2", "122793/1600"),
    ]:
        require(Q(u) * old[key] == Q(radicand), "published small-k radical")
    gains = {
        "odd": 55510,
        "star": 14222,
        "pair": 4524,
        "bi": 4811,
        "ang": 7842,
        "tri": 10240,
        "sq": 15136,
        "gi": 15463,
    }
    for key, thousandths in gains.items():
        percent = 100 * (old[key] / den[key, Q(100)] - 1)
        require(round(1000 * percent) == thousandths, "displayed percentage")
    require(4 * Q("8.2391") == Q("32.9564"), "bipartite four-planar coefficient")
    for N in [1, 2, 7]:
        require(
            (11 * N + 2) - 25 * N + 14 * N == 2 and 3 * (6 * N) + 4 * (8 * N) == 50 * N,
            "Euler budget example",
        )
        require(
            6 * N + 2 * (2 * N) == 2 * (5 * N) and 2 * (10 * N) == 4 * (5 * N),
            "corner and crossing incidence totals",
        )
    # Four, three and two actual witnesses, with strictly fractional probabilities.
    # These sensitivity certificates do not assert that every replay improves its seed.
    for line, r, c, p, d, D in [
        (root_line(1, 3), 2, 4, ".99", 7, "41.464"),
        (root_line(3, "8.5"), 4, 4, ".99", 5, "16.519"),
        (gi, 3, "3.597", ".79", 5, "13.537"),
    ]:
        require(
            cubic(replay(line, r, Q(c), Q(p)), Q(d)) >= 1 / Q(D), "fractional replay"
        )
    for key, d, D in rows:
        base = old[key.split("-")[0]]
        require(D < base, (key, d, "strict improvement over reference coefficient"))
        if d == 100:
            print(key, "D =", D, "gain (%) =", 100 * (base / D - 1))


def kernel_tests():
    for a in map(Q, ["1", "2", "5/2", "3", "12/5", "4.01"]):
        for k in range(12):
            for q in map(Q, ["1/2", "1/4", "2/3", "1"]):
                val = transformed(a, k, q)
                require(
                    val == binom_mean(k, q, lambda j: kernel(a, j)), "binomial identity"
                )
                nxt = transformed(a, k + 1, q)
                require(
                    val >= nxt and val + transformed(a, k + 2, q) >= 2 * nxt,
                    "convex kernel",
                )
            b = Q(11, 2)
            p = Q(3, 5)
            require(
                degree_bonus(a, b, p, k)
                == binom_mean(k, p, lambda j: positive(b - a * j)),
                "truncated binomial degree bonus",
            )

    edges = list(combinations(range(5), 2))
    masks = [(1 << u) | (1 << v) for u, v in edges]
    p = Q(1, 2)
    for graph in range(1 << len(edges)):
        chosen = [e for i, e in enumerate(masks) if graph >> i & 1]
        counts = [sum((e & v) == e for e in chosen) for v in range(32)]
        for a in (Q(1), Q(5, 2)):
            f = [kernel(a, j) for j in range(11)]
            actual = sum(f[j] for j in counts) / 32
            require(
                actual >= transformed(a, len(chosen), p * p),
                "shared-endpoint splitting",
            )
    pairs = list(combinations(range(4), 2))
    for mask in range(64):
        pairs_here = [p for i, p in enumerate(pairs) if mask >> i & 1]
        adj = [
            {v for u, v in pairs_here if u == e} | {u for u, v in pairs_here if v == e}
            for e in range(4)
        ]
        for a in (Q(1), Q(5, 2)):
            expectation = 0
            for order in permutations(range(4)):
                past = set()
                kept = set()
                rhs = 0
                for e in order:
                    before = len(adj[e] & past)
                    past.add(e)
                    if before < a:
                        kept.add(e)
                    rhs += positive(a - before)
                require(
                    a * len(kept) - sum({u, v} <= kept for u, v in pairs_here) >= rhs,
                    "ordering",
                )
                expectation += rhs
            require(
                expectation / 24 == sum(kernel(a, len(neigh)) for neigh in adj),
                "uniform ranks",
            )
    print("1024 partner graphs; 1536 graph/order combinations at each of two slopes")


def stress(n, edges, conflicts):
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    overlap = [edge_masks[i] | edge_masks[j] for i, j in conflicts]
    require(all(v.bit_count() == 4 for v in overlap), "four endpoints")
    m = len(edges)
    X = len(conflicts)
    pairs = [(1 << i) | (1 << j) for i, j in conflicts]
    adj = [
        sum(1 << j for i, j in conflicts if i == e)
        + sum(1 << i for i, j in conflicts if j == e)
        for e in range(m)
    ]
    a = Q(3, 2)
    b = Q(0)
    caps = {r: Q(0) for r in (1, 2, 3, 4)}
    for mask in range(1, 1 << m):
        vertices = 0
        mx = 0
        for e, en in enumerate(edge_masks):
            if mask >> e & 1:
                vertices |= en
                mx = max(mx, (adj[e] & mask).bit_count())
        v = vertices.bit_count()
        size = mask.bit_count()
        x = sum(mask & s == s for s in pairs)
        b = max(b, (a * size - x) / v)
        for r in caps:
            if mx < r:
                caps[r] = max(caps[r], Q(size, v))
    if b == 0:
        return
    q = a.denominator
    t = Q(1, 5)
    aa, bb = lattice((a, b), t, q)
    require(X >= aa * m - bb * n, "lattice on host")
    xv = [sum(s >> v & 1 for s in overlap) for v in range(n)]
    dv = [sum(s >> v & 1 for s in edge_masks) for v in range(n)]
    g = [x - a * d + b for x, d in zip(xv, dv)]
    eligible = sum(1 << v for v in range(n) if g[v] > 0)
    require(sum(xv) == 4 * X and sum(dv) == 2 * m, "endpoint counts")
    loss = 4 * t - 1 + (1 - t) ** 4
    expected = 0
    for hit in range(1 << n):
        if hit & ~eligible:
            continue
        w = t ** hit.bit_count() * (1 - t) ** (eligible.bit_count() - hit.bit_count())
        surv = sum(not (hit & e) for e in edge_masks)
        cross = sum(not (hit & s) for s in overlap)
        local = X - cross - a * (m - surv) + b * hit.bit_count()
        require(X >= a * m - b * n + local, "remainder after vertex deletion")
        expected += w * local
    require(expected >= t * sum(map(positive, g)) - loss * X, "vertex loss union bound")
    p = Q(2, 3)
    # Check all vertex samples and colors; each color mask has equal probability.
    cut_edges = cut_x = 0
    samples = []
    for vm in range(1 << n):
        sampled = sum(1 << i for i, e in enumerate(edge_masks) if vm & e == e)
        cutset = sum(
            1 << i for i, e in enumerate(edge_masks) if (vm & e).bit_count() == 1
        )
        cut_edges += cutset.bit_count()
        cut_x += sum(cutset & s == s for s in pairs)
        weights = p ** vm.bit_count() * (1 - p) ** (n - vm.bit_count())
        samples.append((vm, sampled, weights))
        deg = [
            sum(bool(e & 1 << v) and vm & e == e for e in edge_masks)
            for v in range(n)
            if vm >> v & 1
        ]
        xs = sum(sampled & s == s for s in pairs)
        require(
            xs
            >= a * sampled.bit_count()
            - b * vm.bit_count()
            + sum(positive(b - a * j) for j in deg),
            "pruning sampled vertices",
        )
    require(
        cut_edges == m * (1 << n) // 2 and 4 * cut_x == X * (1 << n),
        "random cut identities",
    )
    require(
        sum(w * sum(s & p0 == p0 for p0 in pairs) for _, s, w in samples) == p**4 * X,
        "crossing survival",
    )
    for r, cap in caps.items():
        live = (1 << m) - 1
        marks = []
        while live:
            maximum = max(
                (adj[i] & live).bit_count() for i in range(m) if live >> i & 1
            )
            if maximum < r:
                break
            e = next(
                i
                for i in range(m)
                if live >> i & 1 and (adj[i] & live).bit_count() == maximum
            )
            partners = [j for j in range(m) if adj[e] & live & (1 << j)][:r]
            marks.append((e, sum(1 << j for j in partners)))
            live ^= 1 << e
        require(len(marks) >= m - cap * n, "peel length")
        actual = 0
        for _, sampled, w in samples:
            remaining = sampled
            fired = 0
            for e, ps in marks:
                if sampled & (1 << e) and sampled & ps == ps:
                    require(
                        remaining & ps == ps and remaining & (1 << e),
                        "replay earlier deletion",
                    )
                    remaining ^= 1 << e
                    fired += 1
            before = sum(sampled & s == s for s in pairs)
            after = sum(remaining & s == s for s in pairs)
            require(before - after >= r * fired, "distinct charged marks")
            actual += w * fired
        require(actual >= p ** (2 * r + 2) * len(marks), "all marks survival")
        if a <= r:
            aa, bb = replay((a, b), r, cap, p)
            require(X >= aa * m - bb * n, "replay line")
    for kk, ll in [(1, 2), (4, 6), (7, 8)]:
        aa, bb = ordering((a, b), p, kk, ll)
        require(X >= aa * m - bb * n, "joint secants")


def finite_tests():
    rng = Random(155)
    hosts = [
        (8, [(0, 1), (2, 3), (2, 4), (2, 5), (2, 6)], [(0, i) for i in range(1, 5)]),
        (8, [(0, 1), (2, 3), (4, 5), (6, 7)], list(combinations(range(4), 2))),
        (6, [(0, 1), (2, 3), (4, 5)], [(0, 1), (0, 2)]),
    ]
    edges = [
        (u, v) for u, v in combinations(range(6), 2) if (v - u) % 2 or (u + v) % 3 == 0
    ][:10]
    crossing = [
        (i, j)
        for i, j in combinations(range(len(edges)), 2)
        if edges[i][0] < edges[j][0] < edges[i][1] < edges[j][1]
    ]
    hosts.append((6, edges, crossing))
    for _ in range(36):
        n = rng.randrange(5, 9)
        all_edges = list(combinations(range(n), 2))
        edges = rng.sample(all_edges, rng.randrange(4, min(10, len(all_edges)) + 1))
        density = Q(rng.randrange(1, 6), 6)
        conflicts = [
            (i, j)
            for i, j in combinations(range(len(edges)), 2)
            if set(edges[i]).isdisjoint(edges[j]) and rng.randrange(6) < 6 * density
        ]
        hosts.append((n, edges, conflicts))
    for host in hosts:
        stress(*host)
    print(
        len(hosts), "structured/random hosts, all vertex subsets and all edge subsets"
    )
    p = Q(1, 2)
    require(
        p**6 < p**4, "a two-mark disjoint witness does not survive with probability p^4"
    )


def path_bound(d):
    return Q(648, 17689) / 36 * (Q(13, 8) - 1 / d) ** 3 - Q(5, 16) * (3 + 1 / d) / d**2


def check_path_graph(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    original_paths = [
        tuple(sorted(edge)) for neighbors in adj for edge in combinations(neighbors, 2)
    ]
    if len(set(original_paths)) != len(original_paths):
        return False
    m = len(edges)
    if not m:
        return True
    d = Q(m, n)
    delta = (3 * d).__ceil__()
    port = {}
    degrees = []
    for v, neighbors in enumerate(adj):
        for i, u in enumerate(sorted(neighbors)):
            # One original residue vertex and full segments of delta incidences.
            block = i // delta
            port[v, u] = v if block == len(neighbors) // delta else (v, block)
        degrees.append(len(neighbors) % delta)
    groups = sum(len(ns) // delta for ns in adj)
    degrees += [delta] * groups
    split_adj = {v: [] for v in range(n)}
    for u, v in edges:
        x, y = port[u, v], port[v, u]
        split_adj.setdefault(x, []).append(y)
        split_adj.setdefault(y, []).append(x)
    paths = [
        frozenset((u, w)) for ns in split_adj.values() for u, w in combinations(ns, 2)
    ]
    require(
        len(set(paths)) == len(paths) and all(len(e) == 2 for e in paths),
        "simple path graph",
    )
    require(sorted(degrees) == sorted(map(len, split_adj.values())), "block degrees")
    h = len(paths)
    c = Q(groups, n)
    require(h >= n * (Q(13, 8) * d * d - d) * (1 + 2 * c / 3), "quadratic block bound")
    require(h == sum(comb(len(ns), 2) for ns in split_adj.values()), "path count")
    disk = 0
    for v, ns in split_adj.items():
        middle = comb(len(ns), 2)
        ends = sum(len(split_adj[u]) - 1 for u in ns)
        disk += middle * (middle - 1) // 2 + middle * ends
        for u in ns:
            load = len(ns) + len(split_adj[u]) - 2
            require(load <= 2 * (delta - 1), "tube load")
    require(disk <= Q(5, 4) * m * delta * (delta - 1) ** 2, "vertex disk costs")
    return True


def path_tests():
    require(Q(27) * Q(266, 9) ** 2 / (4 * 6**3) == Q(17689, 648), "ordinary input")
    # Positive constants of completed square and the cube identity.
    require(4 * 9 * Q(3, 4) - Q(31, 6) ** 2 == Q(11, 36), "block discriminant")
    require(
        3 * Q(2, 3) ** 2 - 1 == Q(1, 3) and Q(2, 3) ** 3 == Q(8, 27), "cube expansion"
    )
    require(Q(2, 3) * (Q(13, 8) * 4**2 - 4) >= Q("7.39"), "auxiliary density")
    for d, den in [(25, 395), (30, 328), (40, 280), (50, 262), (100, 239)]:
        require(path_bound(Q(d)) >= Q(1, den), "quartic")
    for d, den, coefficient in [
        (25, 395, "5/79"),
        (30, 328, "15/164"),
        (40, 280, "1/7"),
        (50, 262, "25/131"),
    ]:
        require(Q(d, den) == Q(coefficient), "quartic to cubic")
    value = path_bound(Q(100))
    require(
        value == Q(3286747, 784000000) and value * 100 > 1 / Q("2.386"), "high cubic"
    )
    require(
        Q(2 * 25**3, 395).__ceil__() == 80 and Q(2 * 30**3, 328).__ceil__() == 165,
        "cube root thresholds",
    )
    require(
        100 * (value * 100 * old["sq"] - 1) > 662
        and 100 * (value * 100 * old["gi"] - 1) > 484,
        "geometric comparison",
    )
    all_edges = list(combinations(range(5), 2))
    good = sum(
        check_path_graph(5, [e for i, e in enumerate(all_edges) if mask >> i & 1])
        for mask in range(1 << len(all_edges))
    )
    for n in (15, 32):
        require(check_path_graph(n, [(0, i) for i in range(1, n)]), "hub")
    # Incidence graph of affine points and nonvertical lines over F_7.
    prime = 7
    incidence = [
        (x * prime + y, prime**2 + a * prime + b)
        for x in range(prime)
        for y in range(prime)
        for a in range(prime)
        for b in [(y - a * x) % prime]
    ]
    require(check_path_graph(2 * prime**2, incidence), "incidence graph")
    for d in range(4, 101):
        require(path_bound(Q(d + 1)) > path_bound(Q(d)), "quartic monotonicity sample")
    print(
        good,
        "labelled C4-free graphs on five vertices; two hubs and an affine incidence graph",
    )


def dense_drawings(rows):
    for size in (23, 201, 202, 350):
        n = size
        m = comb(n, 2)
        x = comb(n, 4)
        for key, d, D in rows:
            if key in ("odd", "star", "pair", "odd-uncut") and m >= d * n:
                require(x * D * n * n >= m**3, "convex complete graph drawing")
        n = 2 * size
        m = size**2
        x = comb(size, 2) ** 2
        for key, d, D in rows:
            if key not in ("sq", "gi") and m >= d * n:
                require(x * D * n * n >= m**3, "convex complete bipartite drawing")
    for q in (3, 7, 211):
        require(all(q % i for i in range(2, q) if i * i <= q), "field order")
        n, m = 2 * q * q, q**3
        t = comb(q, 2)
        # Points followed by lines on a convex polygon, lexicographic on each side.
        crossings = (
            comb(q * q, 2) * t
            + q * t * t
            + q * q * t
            - (q - 1) * sum(i * (q - i) for i in range(q))
        )
        if q <= 7:
            incidence = [
                (x * q + y, a * q + ((y - a * x) % q))
                for x in range(q)
                for y in range(q)
                for a in range(q)
            ]
            explicit = sum(
                (u - w) * (v - z) > 0 for (u, v), (w, z) in combinations(incidence, 2)
            )
            require(crossings == explicit, "affine incidence chord count")
        for key, d, D in rows:
            if m >= d * n:
                require(crossings * D * n * n >= m**3, "affine incidence cubic")
        if m >= 4 * n:
            require(
                crossings >= path_bound(Q(m, n)) * Q(m**4, n**3),
                "affine incidence quartic",
            )
    print("dense convex drawings, including the C4-free incidence graph over F_211")


if __name__ == "__main__":
    rows = certificates()
    analytic_and_density(rows)
    kernel_tests()
    finite_tests()
    path_tests()
    dense_drawings(rows)
    print(len(rows), "pure-cubic certificates")
    print("PASS")
