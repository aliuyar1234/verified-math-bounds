#!/usr/bin/env python3
"""Exact finite checks for the Track 141 report. Run with ordinary Python 3."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, isqrt, prod
from random import Random

AX = range(4)
Q = F(1, 4)
H = F(1, 2)


def near(bit, width):
    return (1 - width, F(1)) if bit else (F(0), width)


def middle(lo, hi, flip):
    return (1 - hi, 1 - lo) if flip else (lo, hi)


def faces():
    for i, j in combinations(AX, 2):
        for a, b in product(range(2), repeat=2):
            yield ((i, a), (j, b))


def free(face):
    return [i for i in AX if i not in dict(face)]


def edges(face):
    for i in free(face):
        for s in range(2):
            yield tuple(sorted((*face, (i, s))))


def special(face):
    fixed = dict(face)
    if 3 in fixed:
        return {0: 2, 1: 0, 2: 1}[next(i for i in fixed if i != 3)]
    if set(fixed) == {1, 2}:
        return 3
    return None


def strict_skeleton_cover():
    # Coordinates are labeled 0 through 3. A side seed starts the face order.
    fs = list(faces())
    incidence = {e: [f for f in fs if e in edges(f)] for f in fs for e in edges(f)}
    assert len(incidence) == 32
    for e, neighbors in incidence.items():
        assert sum(special(f) == free(e)[0] for f in neighbors) == 1
    order = []
    for z in range(2):
        for i, s in [(1, 0), (0, 0), (0, 1), (2, 0), (2, 1), (1, 1)]:
            order.append(((i, s), (3, z)))
        if z == 0:
            order.extend(f for f in fs if 3 not in dict(f))
    edge_boxes = {}
    rectangles = []
    seed_edge = ((1, 0), (2, 0), (3, 0))

    def initial(f):
        return [(F(dict(f).get(i, 0)),) * 2 for i in AX]

    seed = initial(seed_edge)
    seed[0] = (Q, 1 - Q)
    rectangles.append([(a - F(1, 64), b + F(1, 64)) for a, b in seed])
    for step, f in enumerate(order):
        eps = F(1, 1024 ** (step + 2))
        sp = special(f)
        if sp is not None:
            e = next(
                e
                for e in edges(f)
                if free(e)[0] == sp
                and (e in edge_boxes or (step == 0 and e == seed_edge))
            )
            h = sp
        else:
            e = next(
                e
                for e in edges(f)
                if e in edge_boxes
                and edge_boxes[e][next(iter(set(free(f)) - set(free(e))))][1]
                - edge_boxes[e][next(iter(set(free(f)) - set(free(e))))][0]
                > Q
            )
            h = free(e)[0]
        p = next(i for i in free(f) if i != h)
        bit = dict(e)[p]
        strips = (
            [(6 * eps, H + 3 * eps), (H + 3 * eps, F(1))]
            if sp is not None
            else [(Q + 4 * eps, 1 - Q + eps)]
        )
        for a, b in strips:
            box = initial(f)
            box[h] = (Q - eps, 1 - Q + eps)
            box[p] = middle(a, b, bit)
            rectangles.append(box)
        # Take a smaller change at the edges than at the face.
        eta = eps / 16
        for e in edges(f):
            line = free(e)[0]
            if e in edge_boxes or line == sp:
                continue
            box = initial(e)
            box[line] = (Q, 1 - Q)
            for neighbor in incidence[e]:
                axis = next(i for i in free(neighbor) if i != line)
                depth = (
                    Q - 3 * eta
                    if neighbor == f
                    else eta
                    if special(neighbor) == line
                    else Q + eta
                )
                box[axis] = near(dict(e)[axis], depth)
            edge_boxes[e] = box
    assert len(edge_boxes) == 32
    rectangles += list(edge_boxes.values())
    margin = min(1 - sum(b - a for a, b in r) for r in rectangles)
    assert margin > 0
    rectangles = [
        [(a - slack, b + slack) for a, b in r]
        for r in rectangles
        for slack in [(1 - sum(b - a for a, b in r)) / 16]
    ]
    for v in product(range(2), repeat=4):
        rectangles.append([near(bit, Q - margin / 32) for bit in v])
    assert len(rectangles) == 89
    assert all(
        0 <= sum(b - a for a, b in r) < 1 and all(a <= b for a, b in r)
        for r in rectangles
    )
    return rectangles


def check_rectangles(rectangles):
    # Every closed square is tested as a continuum by sweeping all x-slabs.
    for f in faces():
        h, p = free(f)
        active = [r for r in rectangles if all(r[a][0] <= b <= r[a][1] for a, b in f)]
        ends = sorted({F(0), F(1)} | {x for r in active for x in r[h] if 0 < x < 1})
        for left, right in zip(ends, ends[1:]):
            intervals = sorted(
                r[p] for r in active if r[h][0] <= left and right <= r[h][1]
            )
            top = F(0)
            for a, b in intervals:
                if a <= top:
                    top = max(top, b)
            assert top >= 1, (f, left, right, top)
    return 24


class Interval:
    """Closed rational intervals. Only square roots need rounding."""

    def __init__(self, a, b=None):
        self.lo = F(a)
        self.hi = F(a if b is None else b)
        assert self.lo <= self.hi

    def __add__(a, b):
        b = interval(b)
        return Interval(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return Interval(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + -interval(b)

    def __rsub__(a, b):
        return interval(b) + -a

    def __mul__(a, b):
        b = interval(b)
        v = [x * y for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
        return Interval(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = interval(b)
        assert b.lo * b.hi > 0
        return a * Interval(1 / b.hi, 1 / b.lo)

    def __rtruediv__(a, b):
        return interval(b) / a

    def __pow__(a, k):
        assert isinstance(k, int) and k >= 0 and a.lo >= 0
        return Interval(a.lo**k, a.hi**k)

    def sqrt(a):
        scale = 10**30

        def below(x):
            return isqrt(x.numerator * scale**2 // x.denominator)

        return Interval(F(below(a.lo), scale), F(below(a.hi) + 1, scale))


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def pi_interval():
    def atan_inv(a):
        x = F(1, a)
        p = sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(24))
        return Interval(p, p + x**49 / 49)

    return 16 * atan_inv(5) - 4 * atan_inv(239)


PI = pi_interval()


def kappa(n):
    v = Interval(1 if n % 2 == 0 else 2)
    for j in range(2 if n % 2 == 0 else 3, n + 1, 2):
        v = v * 2 * PI / j
    return v


def lattice(n):
    radius = Interval(F(n * (n + 2), 12 * (n + 1))).sqrt()
    inverse_det = Interval(n + 1).sqrt() * radius**n
    return radius, inverse_det


def partitions(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo, n + 1):
        for tail in partitions(n - i, i):
            yield (i, *tail)


def cell_coefficients(n):
    """Rotation averages of zonotope extrusions, divided by cell volume."""
    N = n + 1
    R, density = lattice(n)
    coeff = [Interval(0) for _ in range(N)]
    forest_counts = [0] * N
    for p in partitions(N):
        j = N - len(p)
        groups = factorial(N) // (
            prod(factorial(i) for i in p) * prod(factorial(p.count(i)) for i in set(p))
        )
        count = groups * prod(i ** (i - 2) for i in p if i > 2)
        forest_counts[j] += count
        coeff[j] += (
            count
            * Interval(prod(p)).sqrt()
            / (N * R) ** j
            * kappa(n - j)
            * density
            / kappa(n)
        )
    assert forest_counts[1] == comb(N, 2) and forest_counts[n] == N ** (N - 2)
    assert (coeff[n] * kappa(n)).lo <= 1 <= (coeff[n] * kappa(n)).hi
    return coeff


def symmetric_estimate(n):
    t, L = {
        5: (F(77451, 100000), F(22132, 10000)),
        6: (F(85235, 100000), F(24839, 10000)),
    }[n]
    coeff = cell_coefficients(n)
    b = [c - L * comb(n, j) * t ** (n - j) / kappa(j) for j, c in enumerate(coeff)]
    correction = max([F(0)] + [sum(b[: i + 1]).hi for i in range(n)])
    return L * (1 + 2 * t) ** n + kappa(n) * sum(b) + (2**n - kappa(n)) * correction


def greedy_steps(N, mass):
    steps = 0
    while N:
        N -= -(-N * mass.denominator // mass.numerator)
        steps += 1
    return steps


def general_estimate(n, t):
    # All projection centers lie in K. Open slack makes the final homothet strict.
    _, density = lattice(n)
    volume = Interval(n**n * (n + 1) ** (n + 1)).sqrt() / factorial(n)
    shell = density * volume * ((1 + t) ** n - (1 - t) ** n) / t**n
    N = shell.hi // 1
    lam = 1 - t - F(1, 10**9)
    mass = (1 + 1 / lam) ** n
    return N, greedy_steps(N, mass)


def abp_four():
    # arcsin(1/3) power series; successive terms have ratio < 1/9.
    x = F(1, 3)
    terms = [
        comb(2 * j, j) * x ** (2 * j + 1) / (4**j * (2 * j + 1)) for j in range(15)
    ]
    asin = Interval(sum(terms), sum(terms) + terms[-1] / 8)
    width = 20 / (3 * PI) * (F(1, 8) + 3 * asin / (4 * PI))
    V = Interval(4**4 * 5**5).sqrt() / 24
    W3 = kappa(4) * Interval(40).sqrt() * width
    W2_BH = (V / 2 + 16 * W3) / 6
    assert W2_BH.lo > V.hi
    return lattice(4)[1] * (11 * V + 4 * W3 + kappa(4))


def det3(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def dual3(a, b, c):
    return tuple((-1) ** i * det3(*(p[:i] + p[i + 1 :] for p in (a, b, c))) for i in AX)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def determinant(rows):
    return dot(rows[0], dual3(*rows[1:]))


def solve(rows, rhs):
    det = determinant(rows)
    assert det
    cols = list(zip(*rows))
    return tuple(F(determinant(cols[:i] + [rhs] + cols[i + 1 :]), det) for i in AX)


def hull(points):
    """Exact 4D incremental convex hull, retaining tetrahedral boundary facets."""
    from math import gcd

    points = list(dict.fromkeys(points))
    rng = Random(81)
    rng.shuffle(points)
    base = [points[0]]
    for p in points[1:]:
        differences = [sub(q, base[0]) for q in base[1:] + [p]]
        d = len(differences)

        def nonzero(cols):
            M = [tuple(v[j] for j in cols) for v in differences]
            if d == 1:
                return M[0][0]
            if d == 2:
                return M[0][0] * M[1][1] - M[0][1] * M[1][0]
            return det3(*M) if d == 3 else determinant(M)

        if any(nonzero(c) for c in combinations(AX, d)):
            base.append(p)
            if len(base) == 5:
                break
    assert len(base) == 5
    inner = tuple(map(sum, zip(*base)))

    def facet(face):
        a, b, c, d = face
        normal = dual3(sub(b, a), sub(c, a), sub(d, a))
        h = dot(normal, a)
        orientation = 5 * h - dot(normal, inner)
        assert orientation
        g = gcd(*normal) * (1 if orientation > 0 else -1)
        return tuple(v // g for v in normal), h // g

    facets = {tuple(sorted(f)): None for f in combinations(base, 4)}
    for f in facets:
        facets[f] = facet(f)
    for p in points:
        visible = [f for f, (u, h) in facets.items() if dot(u, p) > h]
        ridge = set()
        for f in visible:
            del facets[f]
            for t in combinations(f, 3):
                if t in ridge:
                    ridge.remove(t)
                else:
                    ridge.add(t)
        for t in ridge:
            f = tuple(sorted((*t, p)))
            facets[f] = facet(f)
    assert all(max(dot(u, p) for p in points) == h for u, h in set(facets.values()))
    return facets


def extreme_frame(rows):
    # Start with any four independent extreme normals. Successive strict
    # improvements terminate, and every chosen coordinate direction is maximal.
    ordered = sorted(rows)
    frame = list(next(b for b in combinations(ordered, 4) if determinant(b)))
    while True:
        changed = False
        for i in AX:
            cofactor = dual3(*(frame[:i] + frame[i + 1 :]))
            v = max(ordered, key=lambda row: abs(dot(row, cofactor)))
            if abs(dot(v, cofactor)) > abs(dot(frame[i], cofactor)):
                frame[i] = v
                changed = True
        if not changed:
            return frame


def exercise_polytope(points, boxes, forced=None):
    points = list(dict.fromkeys(points))
    delta = {sub(a, b): (a, b) for a in points for b in points}
    difference_hull = hull(delta)
    normals = {tuple(F(x, h) for x in u) for u, h in difference_hull.values()}
    frame = forced or extreme_frame(normals)
    assert all(v in normals for v in frame)
    fK = hull(points)
    base = tuple(min(dot(u, p) for p in points) for u in frame)

    def coords(p):
        return sub(tuple(dot(u, p) for u in frame), base)

    vertices = [coords(p) for p in points]
    mean = tuple(F(sum(v), len(vertices)) for v in zip(*vertices))
    axes = [solve(frame, tuple(int(i == j) for i in AX)) for j in AX]
    mid = []
    for j, v in enumerate(axes):
        assert all(dot(u, v) <= 1 for u in normals)
        for face, (u, h) in difference_hull.items():
            if dot(u, v) != h:
                continue
            weights = solve(list(zip(*face)), v)
            if min(weights) < 0:
                continue
            assert sum(weights) == 1
            lifted = [
                [sum(w * delta[p][side][k] for p, w in zip(face, weights)) for k in AX]
                for side in range(2)
            ]
            a, b = map(coords, lifted)
            assert sub(a, b) == tuple(int(i == j) for i in AX)
            mid.append(tuple((x + y) / 2 for x, y in zip(a, b)))
            break
        else:
            raise AssertionError("no chord witness")
    # Projection inequality. Build exact nearest-point witnesses at two
    # supported vertices using outward support directions.
    plane_data = sorted(set(fK.values()))
    for u, h in plane_data:
        x = next(p for p in points if dot(u, p) == h)
        for v, k in plane_data[:: max(1, len(plane_data) // 7)]:
            p = next(q for q in points if dot(v, q) == k)
            t = F(3, 5)
            y = tuple(a + t * b for a, b in zip(x, u))
            z = tuple(a + F(2, 7) * b for a, b in zip(p, v))
            e = sub(z, y)
            assert 4 * t * dot(u, sub(x, p)) <= dot(e, e)
            assert dot(sub(x, p), sub(x, p)) <= dot(sub(x, z), sub(x, z))
    # Stress the radial lifting step at the worst barycentric weight 1/4.
    # Take the exactly known inner approximation (1-epsilon)*(K-origin).
    origin = tuple(F(sum(z), len(points)) for z in zip(*points))
    epsilon = F(1, 100)
    scale = 1 - epsilon
    lam = 1 - 4 * epsilon - F(1, 1000)
    for face in list(fK)[:: max(1, len(fK) // 12)]:
        x = tuple(F(sum(z), 4) for z in zip(*face))
        witness = points[-1]
        z = tuple(
            scale * (v - c) - lam * (w - c) for v, c, w in zip(face[0], origin, witness)
        )
        inward = tuple(v - d / (4 * scale) for v, d in zip(x, z))
        assert all(dot(u, inward) < h for u, h in plane_data)
    # Integral-scaled normals accelerate the rational sign tests.
    from math import gcd, lcm

    def integer_ray(vector):
        den = lcm(*(F(v).denominator for v in vector))
        nums = tuple(int(v * den) for v in vector)
        g = gcd(*nums) or 1
        return tuple(x // g for x in nums)

    directions = []
    for r in boxes:
        w = [b - a for a, b in r]
        centered = tuple(
            (1 - sum(w)) * mean[j] + sum(w[i] * mid[i][j] for i in AX) for j in AX
        )
        a = sub(tuple((lo + hi) / 2 for lo, hi in r), centered)
        if any(a):
            directions.append(integer_ray(a))
    charges = 0
    for i in AX:
        both = []
        for side in (0, 1):
            face = [p for p in vertices if p[i] == side]
            assert face
            if len(face) == 1:
                directions.append(integer_ray(sub(face[0], mean)))
                charges += 1
            both.append(len(face))
        assert max(both) >= 2
    assert charges <= 4 and len(directions) <= 93
    planes = set(fK.values())
    trans = {u: integer_ray(tuple(dot(u, v) for v in axes)) for u, h in planes}
    for p in points:
        ns = [trans[u] for u, h in planes if dot(u, p) == h]
        assert any(all(dot(n, v) > 0 for n in ns) for v in directions)
    return charges


def stress(boxes):
    cube = list(product((-1, 1), repeat=4))
    cross = [tuple(sign * int(j == i) for j in AX) for i in AX for sign in (-1, 1)]
    tri = [(-1, -1), (2, -1), (-1, 2)]
    tetra = [(0, 0, 0), (2, 0, 0), (0, 2, 0), (0, 0, 2)]
    ring = [(5, 0), (3, 4), (0, 5), (-3, 4), (-5, 0), (-3, -4), (0, -5), (3, -4)]
    examples = {
        "cube": cube,
        "simplex": [(0, 0, 0, 0)] + [tuple(int(i == j) for i in AX) for j in AX],
        "cross-polytope": cross,
        "tetrahedron x interval": [p + (s,) for p in tetra for s in (-1, 1)],
        "triangle x triangle": [a + b for a in tri for b in tri],
        "octagonal disk x square": [
            a + b for a in ring for b in product((-1, 1), repeat=2)
        ],
        "polyhedral cylinder": [
            p[:3] + (s,) for p in cross if not p[3] for s in (-1, 1)
        ],
        "double cone": [p + (0,) for p in product((-1, 1), repeat=3)]
        + [(0, 0, 0, -3), (0, 0, 0, 3)],
        "truncated cube": [tuple(2 * z for z in v) for v in cube[:-1]]
        + [tuple(1 if i == j else 2 for i in AX) for j in AX],
        "perturbed parallelotope": [
            (7 * a + b, 7 * b + c, 7 * c + d, 7 * d + int(a == b == c == 1))
            for a, b, c, d in cube
        ],
    }
    rng = Random(141)
    for t in range(3):
        examples[f"random hull {t + 1}"] = [
            tuple(rng.randrange(-7, 8) for _ in AX) for _ in range(12)
        ]
    for name, points in examples.items():
        print(
            f"  {name}: at most {exercise_polytope(points, boxes)} charged contacts",
            flush=True,
        )
    spike = list(product((0, 18), repeat=4)) + [
        tuple(20 if j == i else 9 for j in AX) for i in AX
    ]
    axes = [tuple(F(int(i == j), 20) for j in AX) for i in AX]
    assert exercise_polytope(spike, boxes, axes) == 4
    print("  one-sided spikes: all four exceptional contacts charged")
    # Centered unit axial chords of the curved products give every sign ray
    # through the sixteen corner boxes of the actual skeleton certificate.
    for v in product((-1, 1), repeat=4):
        assert any(
            all((a + b - 1) * sign > 0 for (a, b), sign in zip(r, v))
            and len({abs(a + b - 1) for a, b in r}) == 1
            for r in boxes
        )
    # Exact tangent tests on the genuine curved products and cylinder. The
    # signed-magnitude dominant coordinate always has positive scalar product.
    for a, b in ring:
        assert a * a + b * b == 25
        for c, d in ring:
            # At any disk boundary point, choose the outward signed dominant axis.
            v = max(((1, 0), (-1, 0), (0, 1), (0, -1)), key=lambda u: dot(u, (a, b)))
            w = max(((1, 0), (-1, 0), (0, 1), (0, -1)), key=lambda u: dot(u, (c, d)))
            assert dot(v, (a, b)) > 0 and dot(w, (c, d)) > 0
    for x in [(1, 0, 0), (0, 1, 0), (0, 0, -1), (2, 2, 1), (-2, 1, -2)]:
        for sign in (-1, 1):
            d = tuple(1 if y >= 0 else -1 for y in x) + (sign,)
            assert dot(d[:3], x) > 0 and d[3] * sign > 0
    # Coordinate shadow for the cube is three-dimensional. Every unperturbed
    # D4 root has two zero coordinates and misses the all-ones cube vertex.
    assert all(
        0 in v for v in product((-1, 0, 1), repeat=4) if sum(a * a for a in v) == 2
    )
    # A nongeneric cube facet normal can expose opposite corners simultaneously.
    assert (
        len([p for p in cube if sum(p) == 4])
        == len([p for p in cube if sum(p) == -4])
        == 1
    )


def three_dimensional_obstruction():
    # A degenerate (coordinate) shadow of the 4-cube contains its whole
    # side facet. Four affine-independent facet points witness dimension 3.
    pts = [(1, -1, -1, -1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]
    assert det3(*(sub(v, pts[0])[1:] for v in pts[1:])) != 0
    assert all(x[0] == 1 for x in pts)  # vertical direction is e4


def certify_simplex_widths():
    # All transcendental evaluations are bracketed. Decimal.exp is specified
    # correctly rounded. Endpoints of the rational Gaussian grid are exact.
    from decimal import Decimal, localcontext

    M = 1000
    u = 10**14

    def quant(x):
        return Interval(F(x.lo * u // 1, u), F(-((-x.hi * u) // 1), u))

    inv = quant(1 / (2 * PI).sqrt())

    def normal_phi(k):
        x = -Decimal(k * k) / Decimal(2 * M * M)
        e = x.exp()
        return quant(Interval(F(e.next_minus()), F(e.next_plus())) * inv)

    with localcontext() as ctx:
        ctx.prec = 35
        previous = normal_phi(0)
        cdf = Interval(H)
        sums = {6: F(0), 7: F(0)}
        for k in range(8 * M + 1):
            if k:
                val = normal_phi(k)
                cdf = cdf + (val + previous) / (2 * M)
                previous = val
            # |phi''| <= 1 on [0,infty). The trapezoid remainder on [0,k/M].
            lower = max(H, cdf.lo - F(k, 12 * M**3))
            for m in sums:
                value = 1 - lower**m - (1 - lower) ** m
                weight = 1 if k in (0, 8 * M) else 2
                sums[m] += F(weight * (-((-value * u) // 1)), u)
        for m, total in sums.items():
            n = m - 1
            g_integral = (
                total / (2 * M) + F(8 * (2 * m * m), 12 * M * M) + m * previous.hi
            )
            # Gamma(n/2)/(2 Gamma((n+1)/2)).
            prefactor = 3 * PI.sqrt() / 16 if n == 5 else 8 / (15 * PI.sqrt())
            limit = {5: F(4215, 10000), 6: F(407, 1000)}[n]
            assert (prefactor * g_integral).hi < limit


def quadratic_net(n):
    t, h = {5: (F(195, 100), F(336, 1000)), 6: (F(255, 100), F(312, 1000))}[n]
    _, density = lattice(n)
    V = Interval(n**n * (n + 1) ** (n + 1)).sqrt() / factorial(n)
    w = Interval(2 * n * (n + 1)).sqrt() * {5: F(4215, 10000), 6: F(407, 1000)}[n]
    U = [min(V.hi, (kappa(n) * w ** (n - j)).hi) for j in range(n + 1)]
    N = (
        density
        * sum(
            comb(n, j) * U[j] * ((t + h) ** j - (t - h) ** j) for j in range(1, n + 1)
        )
        / h**n
    ).hi // 1
    lam = 1 - F(n * h * h, 4 * t) - F(1, 10**9)
    return N, greedy_steps(N, (1 + 1 / lam) ** n)


def log_interval(x):
    def series(v):
        y = (v - 1) / (v + 1)
        p = 2 * sum(y ** (2 * i + 1) / (2 * i + 1) for i in range(20))
        return Interval(p, p + 2 * y**41 / (41 * (1 - y * y)))

    t = 0
    while x >= 2:
        x /= 2
        t += 1
    return series(x) + t * series(F(2))


def reference_fractional(n, d):
    v = n * ((2 - 2 * d) / (1 - 2 * d)) ** n * log_interval(4 / d + 2)
    assert v.lo // 1 == v.hi // 1
    return 1 - ((-v.hi) // 1)


def check_lattice_formulas():
    for n in (4, 5, 6):
        N = n + 1
        z = [F(2 * i - N - 1, 2 * N) for i in range(1, N + 1)]
        assert sum(z) == 0 and dot(z, z) == F(n * (n + 2), 12 * N)
        for k in range(1, N):
            assert sum(z[-k:]) == F(k * (N - k), 2 * N)
        # A cube has intrinsic volumes C(n,i)*2^i. Its Wills bound is equality.
        t = F(3, 4)
        assert sum(comb(n, i) * (2 * t) ** i for i in range(n + 1)) == (1 + 2 * t) ** n
    # Smallest fractional-rounding step is computed with ceil, including exact ties.
    assert greedy_steps(4, F(2)) == 3
    assert reference_fractional(5, F(34, 1000)) == 917
    assert reference_fractional(6, F(29, 1000)) == 2277


if __name__ == "__main__":
    check_lattice_formulas()
    boxes = strict_skeleton_cover()
    print(
        "Skeleton:",
        len(boxes),
        "strict boxes covering",
        check_rectangles(boxes),
        "closed squares",
    )
    baseline = abp_four()
    assert F(16796951, 100000) < baseline.lo <= baseline.hi < F(16796952, 100000)
    print("Whole-ball ABP expression in dimension 4 lies strictly between 167 and 168.")
    for n, t, result in [(5, F(114, 1000), 497), (6, F(98, 1000), 1322)]:
        count, steps = general_estimate(n, t)
        assert steps == result
        print(f"General {n}D: {count} net points give {steps} directions")
    certify_simplex_widths()
    for n, result in [(5, 405), (6, 1094)]:
        count, steps = quadratic_net(n)
        assert steps == result
        print(
            f"General {n}D after quadratic approximation: {count} points, {steps} directions"
        )
    for n, result in [(5, 234), (6, 965)]:
        v = symmetric_estimate(n)
        lower = {5: 23473529, 6: 96566493}[n]
        assert F(lower, 100000) < v.lo <= v.hi < F(lower + 1, 100000)
        assert v.hi // 1 == result
        print(f"Symmetric {n}D: the cell average is strictly below {result + 1}")
    three_dimensional_obstruction()
    stress(boxes)
    print("All checks passed.")
