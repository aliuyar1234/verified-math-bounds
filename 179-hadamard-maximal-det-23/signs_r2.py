"""Exact sign realizability checks for serialized square Gram candidates."""

from math import gcd, prod
from itertools import product
from collections import defaultdict
from functools import lru_cache


def decode(n, line):
    fields = list(map(int, line.split()[1:]))
    k, depth = fields[:2]
    masks, changes = fields[2 : n + 2], fields[n + 2 :]
    assert depth == len(changes) and changes == sorted(changes) and len(masks) == n
    assert all(0 < r < 1 << n and (r >> i) & 1 for i, r in enumerate(masks))
    a = [[n if i == j else 4 * ((r >> j) & 1) - 1 for j in range(n)] for i, r in enumerate(masks)]
    assert a == list(map(list, zip(*a)))
    for code in changes:
        i, j = divmod(code, n)
        assert 0 <= j < i < n
        a[i][j] = a[j][i] = a[i][j] + (4 if a[i][j] > 0 else -4)
    return k, a


def compress(A):
    n = len(A)
    a = n - 3
    assert all(A[i][i] == n and len(A[i]) == n for i in range(n))
    groups = {}
    for i, r in enumerate(A):
        key = tuple(t - a * (i == j) for j, t in enumerate(r))
        groups.setdefault(key, []).append(i)
    reps = [g[0] for g in groups.values()]
    H = tuple(tuple(r[i] for i in reps) for r in groups)
    return tuple(map(len, groups.values())), H, list(groups.values())


def divided(x, d):
    q, r = divmod(x, d)
    assert r == 0
    return q


def compressed_inverse(sizes, H, k):
    n = sum(sizes)
    a = n - 3
    m = len(sizes)
    # [C | H], where GZ = ZC for the class incidence matrix Z.
    C = [
        [a * (i == j) + x * s for j, (x, s) in enumerate(zip(r, sizes))] + list(r)
        for i, r in enumerate(H)
    ]
    d = 1
    for i in range(m):
        p = C[i]
        e = p[i]
        assert e > 0
        for j in range(i + 1, m):
            r = C[j]
            t = r[i]
            for l in range(i + 1, 2 * m):
                r[l] = divided(r[l] * e - t * p[l], d)
        d = e
    assert d * a ** (n - m) == k * k * 4 ** (n - 1)
    # Solve C R = -k^2 H, with a final exact check of each division.
    R = [None] * m
    for i in reversed(range(m)):
        row = [-k * k * x for x in C[i][m:]]
        for j in range(i + 1, m):
            v = C[i][j]
            row = [x - v * y for x, y in zip(row, R[j])]
        R[i] = tuple(divided(x, C[i][i]) for x in row)
    assert R == list(zip(*R))
    return R


def dot(x, y):
    return sum(map(int.__mul__, x, y))


def simple_types(R, sizes, k):
    # A single scalar projection screens the entire modular equation.
    # Collisions are harmless. Matched pairs are checked against every row.
    D = k * k
    m = len(sizes)
    key = tuple(sum(a * pow(257, j, k) for j, a in enumerate(r)) % k for r in R)
    total = prod(x + 1 for x in sizes)
    split = 0
    while prod(1 + x for x in sizes[:split]) ** 2 < total:
        split += 1

    def halves(lo, hi):
        aux = [((), 0)]
        for s, z in zip(sizes[lo:hi], key[lo:hi]):
            aux = [(x + (a,), y + a * z) for a in range(-s, s + 1, 2) for x, y in aux]
        return aux

    left = defaultdict(list)
    for x, z in halves(0, split):
        if next((a for a in x if a), 0) <= 0:
            left[(-z) % k].append(x)
    for y, z in halves(split, m):
        for x in left.get(z % k, ()):
            b = x + y
            if next(a for a in b if a) > 0:
                continue
            v = tuple(dot(r, b) for r in R)
            if all(a % k == 0 for a in v) and dot(v, b) == -3 * D:
                yield b, v


@lru_cache(maxsize=60)
def packed_basis(sizes, bits):
    # Cartesian product in lexicographic order. The first ceil(L/2)
    # entries include one of x,-x, with the all-zero x if present.
    L = (prod(1 + s for s in sizes) + 1) // 2
    from itertools import islice

    values = list(islice(product(*(range(-s, s + 1, 2) for s in sizes)), L))
    units = ((1 << (bits * L)) - 1) // ((1 << bits) - 1)

    def packed(xs):
        # A signed integer sum, not a componentwise modular encoding.
        return (
            int.from_bytes(b"".join((a + 1024).to_bytes(bits // 8, "little") for a in xs), "little")
            - 1024 * units
        )

    cols = list(zip(*values))
    xs = [packed(v) for v in cols]
    xx = [
        (i, j, packed(a * b for a, b in zip(row, cols[j])))
        for i, row in enumerate(cols)
        for j in range(i + 1)
    ]
    return units, values, xs, xx


def packed_types(R, sizes, k):
    n = sum(sizes)
    m = len(sizes)
    # Reorder classes only within the enumeration.
    perm = sorted(range(m), key=sizes.__getitem__)
    nums = tuple(sizes[i] for i in perm)
    g = gcd(3 * k * k, *(x for row in R for x in row))
    c = 3 * k * k // g
    M = [[R[i][j] // g for j in perm] for i in perm]
    bound = c + n * n * max(abs(x) for row in M for x in row)
    bits = 8 * ((bound.bit_length() + 8) // 8)
    bits = max(16, bits)
    assert bound < 1 << (bits - 1)
    # Fill as many lanes as useful while keeping the basis small.
    L = 1
    split = 0
    while split < m and L * (nums[split] + 1) <= 4096:
        L *= nums[split] + 1
        split += 1
    unit, values, xs, xx = packed_basis(nums[:split], bits)
    high = unit << (bits - 1)
    base = high + c * unit + sum(v * M[i][j] * (1 + (i != j)) for i, j, v in xx)
    forms = [2 * sum(x * a for x, a in zip(xs, r)) for r in M[split:]]
    right = [r[split:] for r in M[split:]]
    for y in product(*(range(-s, s + 1, 2) for s in nums[split:])):
        q = sum(a * dot(y, r) for a, r in zip(y, right))
        z = base + dot(y, forms) + unit * q
        hits = z & ~(z - unit) & high
        while hits:
            j = hits.bit_length() // bits - 1
            hits ^= 1 << ((j + 1) * bits - 1)
            w = values[j] + y
            if next(a for a in w if a) > 0:
                continue
            b = [0] * m
            for i, a in zip(perm, w):
                b[i] = a
            b = tuple(b)
            v = tuple(dot(r, b) for r in R)
            assert dot(v, b) == -3 * k * k
            if all(a % k == 0 for a in v):
                yield b, v


def types_for(R, sizes, k):
    """Meet in the middle on one necessary modular equation.

    When that projection permits many collisions, discard all work on it
    and use the exact packed quadratic enumeration. Tuning constants only
    affect which exhaustive algorithm is used.
    """
    m = len(sizes)
    # Choose the projection of greatest order among single rows.
    g, j = min((gcd(k, *(2 * x for x in r)), j) for j, r in enumerate(R))
    q = k // g
    total = prod(z + 1 for z in sizes)
    if q * 512 < total or total < 10000:
        yield from packed_types(R, sizes, k)
        return
    row = R[j]
    rhs, rem = divmod(dot(row, sizes), g)
    if rem:
        return
    # Small factors with nonzero projection first. This only reorders classes.
    step = [divided(2 * x, g) % q for x in row]
    perm = sorted(range(m), key=lambda i: (int(not step[i]), sizes[i]))
    # Balance two halves with the left truncated.
    split = 0
    best = 1 << 30
    v = 1
    for i, j in enumerate(perm):
        v *= sizes[j] + 1
        r = (v + 1) // 2 + total // v
        if r < best:
            best = r
            split = i + 1

    def sums(ii):
        t = [0]
        for j in reversed(ii):
            s = step[j]
            if sizes[j] == 1:
                t += [x + s for x in t]
            else:
                t = [x + a * s for a in range(sizes[j] + 1) for x in t]
        return t

    L, Rt = perm[:split], perm[split:]
    left = sums(L)
    right = sums(Rt)
    table = {}
    for i in range((len(left) + 1) // 2):
        table.setdefault(left[i] % q, []).append(i)
    pairs = []
    for j, z in enumerate(right):
        if v := table.get((rhs - z) % q):
            if len(pairs) + len(v) > min(800, 20 + total // 6000):
                yield from packed_types(R, sizes, k)
                return
            pairs.extend((i, j) for i in v)
    for l, r in pairs:
        b = [0] * m
        for js, pos in ((L, l), (Rt, r)):
            for j in reversed(js):
                pos, a = divmod(pos, sizes[j] + 1)
                b[j] = 2 * a - sizes[j]
        if next(b[j] for j in perm if b[j]) > 0:
            continue
        b = tuple(b)
        v = tuple(dot(r, b) for r in R)
        if all(x % k == 0 for x in v) and dot(v, b) == -3 * k * k:
            yield b, v


def filter_types(sizes, H, R, k):
    n = sum(sizes)
    a = n - 3
    D = k * k
    m = len(sizes)
    pairs = [(i, j) for i in range(m) for j in range(i, m)]
    goal = tuple(sizes[i] * sizes[j] * H[i][j] + (i == j) * a * sizes[i] for i, j in pairs)
    data = list(types_for(R, sizes, k))
    if not data:
        return "empty", None
    types, images = zip(*data)
    products = [tuple(x[i] * x[j] for i, j in pairs) for x in types]

    def prune(ids):
        for j, u in enumerate(goal):
            vals = {products[i][j] for i in ids}
            if not vals:
                return []
            lo, hi = min(vals), max(vals)
            if u < n * lo or u > n * hi:
                return []
            if lo != hi:
                g = gcd(*(z - lo for z in vals))
                if (u - n * lo) % g:
                    return []
                if u in (n * lo, n * hi):
                    ids = [i for i in ids if n * products[i][j] == u]
        return ids

    ids = prune(list(range(len(types))))
    if not ids:
        return "moment", None

    def comp(i, j):
        q, rem = divmod(-dot(images[i], types[j]), D)
        if rem:
            return False
        lo = sum(abs(x + y) - s for x, y, s in zip(types[i], types[j], sizes))
        hi = sum(s - abs(x - y) for x, y, s in zip(types[i], types[j], sizes))
        return lo <= q <= hi and (q - lo) % 4 == 0

    compat = {i: {j for j in ids if comp(i, j)} for i in ids}
    live = set(ids)
    while live:
        new = {i for i in live if prune((live & compat[i]) | {i})}
        if new == live:
            break
        live = new
    if not live:
        return "pair", None
    if len(live) < m:
        return "rank", None
    return "live", (types, images, products, goal, compat, live)


def cliques(vertices, compat):
    # All maximal cliques of the simple compatibility graph.
    nbr = {i: (compat[i] & vertices) - {i} for i in vertices}

    def visit(cur, P, X):
        if not P and not X:
            yield tuple(sorted(cur))
            return
        pivot = max(P | X, key=lambda j: len(P & nbr[j]))
        for i in sorted(P - nbr[pivot]):
            yield from visit(cur + [i], P & nbr[i], X & nbr[i])
            P.remove(i)
            X.add(i)

    yield from visit([], set(vertices), set())


def counts_for(n, ids, products, goal, compat):
    # RREF over F_1009. Integer counts are uniquely recoverable from their
    # residues because the total number of columns is n < 1009.
    p = 1009
    d = len(ids)
    rows = [[1] * d + [n]] + [
        [products[i][j] % p for i in ids] + [v % p] for j, v in enumerate(goal)
    ]
    piv = []
    for j in range(d):
        h = len(piv)
        z = next((i for i in range(h, len(rows)) if rows[i][j]), None)
        if z is None:
            continue
        rows[h], rows[z] = rows[z], rows[h]
        t = pow(rows[h][j], -1, p)
        rows[h] = [(x * t) % p for x in rows[h]]
        for k, r in enumerate(rows):
            if k != h and r[j]:
                rows[k] = [(x - r[j] * y) % p for x, y in zip(r, rows[h])]
        piv.append(j)
    if any(r[-1] for r in rows[len(piv) :]):
        return
    free = [j for j in range(d) if j not in piv]
    values = [0] * d
    caps = [n if i in compat[i] else 1 for i in ids]

    def visit(at, left):
        if at < len(free):
            j = free[at]
            for w in range(min(caps[j], left) + 1):
                values[j] = w
                yield from visit(at + 1, left - w)
            return
        for j, r in zip(piv, rows):
            t = (r[-1] - sum(r[a] * values[a] for a in free)) % p
            if t > min(caps[j], left):
                return
            values[j] = t
            left -= t
        if left:
            return
        solution = tuple((i, w) for i, w in zip(ids, values) if w)
        if all(sum(w * products[i][j] for i, w in solution) == v for j, v in enumerate(goal)):
            yield solution

    yield from visit(0, n)


def multiplicities(sizes, data):
    types, images, products, goal, compat, live = data
    seen = set()
    for ids in cliques(live, compat):
        if len(ids) < len(sizes):
            continue
        for sol in counts_for(sum(sizes), ids, products, goal, compat):
            if len(sol) >= len(sizes) and sol not in seen:
                seen.add(sol)
                yield sol


def gram(X):
    return [[dot(x, y) for y in X] for x in X]


def realize(A, k, groups, data, counts):
    # Choose actual sign columns. The bit value 1 means +1.
    from itertools import combinations

    types, images, _, _, _, _ = data
    n = len(A)
    ids = [i for i, w in counts]
    init = {i: w for i, w in counts}
    choices = {}
    for i in ids:
        options = [0]
        for cls, b in zip(groups, types[i]):
            masks = [sum(1 << j for j in c) for c in combinations(cls, (len(cls) + b) // 2)]
            options = [x | m for x in options for m in masks]
        choices[i] = options
    dist = {}
    for i in ids:
        for j in ids:
            if i == j and init[i] < 2:
                continue
            q = divided(-dot(images[i], types[j]), k * k)
            dist[i, j] = divided(n - q, 2)

    def visit(left, options, cols, parts):
        if not left:
            X = [[1 if (c >> j) & 1 else -1 for c in cols] for j in range(n)]
            assert gram(X) == A
            return X
        # Row permutations inside equal-prefix cells preserve the partial solution.
        i = min(left, key=lambda j: (len(options[j]), -left[j], j))
        rest = left.copy()
        rest[i] -= 1
        if not rest[i]:
            del rest[i]
        for mask in options[i]:
            sub = []
            for block in parts:
                lo = tuple(j for j in block if (mask >> j) & 1)
                if lo != block[: len(lo)]:
                    break
                if len(lo) > 1:
                    sub.append(lo)
                if len(block) - len(lo) > 1:
                    sub.append(block[len(lo) :])
            else:
                nxt = {}
                for j, num in rest.items():
                    d = dist[i, j]
                    nxt[j] = [z for z in options[j] if (z ^ mask).bit_count() == d]
                    if len(nxt[j]) < num:
                        break
                else:
                    v = visit(rest, nxt, cols + [mask], sub)
                    if v is not None:
                        return v
        return None

    return visit(init, choices, [], [tuple(g) for g in groups if len(g) > 1])


def solve(A, k):
    sizes, H, groups = compress(A)
    R = compressed_inverse(sizes, H, k)
    reason, data = filter_types(sizes, H, R, k)
    if reason != "live":
        return reason, None
    any_counts = False
    for sol in multiplicities(sizes, data):
        any_counts = True
        X = realize(A, k, groups, data, sol)
        if X is not None:
            return "witness", X
    return ("signs" if any_counts else "multiplicity"), None


def gram_key(A):
    """Independent isomorphism test on weighted true-twin quotients.

    Components split at the -1 entries. Refinement uses full tuples of
    sorted coloured neighbourhoods. Every leaf retains all edge weights.
    """
    s, H, _ = compress(A)
    m = len(s)

    def labelled(piece):
        def refine(cells):
            while True:
                out = []
                for cell in cells:
                    if len(cell) == 1:
                        out.append(cell)
                        continue
                    sub = defaultdict(list)
                    for i in cell:
                        sig = tuple(tuple(sorted(H[i][j] for j in c)) for c in cells)
                        sub[sig].append(i)
                    out.extend(sub[v] for v in sorted(sub))
                if len(out) == len(cells):
                    break
                cells = out
            for j, c in enumerate(cells):
                if len(c) > 1:
                    # Individualize a vertex. Interchangeable vertices give
                    # the same branch, so only one representative is needed.
                    reps = []
                    for i in c:
                        if not any(
                            all(H[i][b] == H[k][b] for b in piece if b not in (i, k)) for k in reps
                        ):
                            reps.append(i)
                    if len(reps) > 1:
                        return min(
                            refine(cells[:j] + [[i], [k for k in c if i != k]] + cells[j + 1 :])
                            for i in reps
                        )
            v = [i for c in cells for i in c]
            return tuple(s[i] for i in v), tuple(H[i][j] for b, i in enumerate(v) for j in v[:b])

        return refine([[i for i in piece if s[i] == z] for z in sorted({s[i] for i in piece})])

    todo = set(range(m))
    pieces = []
    while todo:
        current = [todo.pop()]
        for i in current:
            adjacent = [j for j in todo if H[i][j] != -1]
            current.extend(adjacent)
            todo.difference_update(adjacent)
        pieces.append(labelled(current))
    # Every piece has a length, that many class sizes, and the known
    # number of lower-triangular entries. This encoding is lossless.
    return b"".join(bytes((len(a), *a, *(x + 24 for x in b))) for a, b in sorted(pieces))
