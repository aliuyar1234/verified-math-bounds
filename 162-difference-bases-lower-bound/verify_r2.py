"""Round 2 certificates. All accepted signs use Fraction or integer arithmetic."""

import gzip
import json
from fractions import Fraction as F
from pathlib import Path

import verify_r1 as r1


def demand(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def d_lower(x):
    # For 0 <= t <= pi, 1-cos(t) is increasing. Taylor through fourth
    # order gives a lower bound for all real t.
    a = r1.TH * x
    demand(0 <= a <= 3, "distance lower bound outside monotonicity region")
    return r1.down(a * a / 2 - a**4 / 24 + a**6 / 720 - a**8 / 40320)


def winding_certificate(weights, verbose=True):
    """Minimum deficit of any doubled-period lift of this projected measure."""
    hlo, hhi = r1.certify_period()
    Llo, Lhi = 2 * hlo, 2 * hhi
    n = len(weights)
    atom = 623141788
    demand(n == 262144 and min(weights) >= 0, "frozen projection dimensions")
    mass_hi = atom + Lhi * sum(weights) / n
    # Arc endpoints are given in physical coordinates. Whole cells only.
    a, b, c, d = map(F, (".341", ".390", ".660", ".398"))
    arcs = [(F(0), F(0)), (a, b), (c, Llo - c), (Lhi - d, Llo - a), (Llo, Lhi)]
    probs = [r1.down(atom / mass_hi)]
    for lo, hi in arcs[1:-1]:
        first = -((-lo * n) // Llo)
        stop = (hi * n) // Lhi
        demand(0 <= first < stop <= n, "nonempty contained cells")
        probs.append(r1.down(Llo * sum(weights[first:stop]) / (n * mass_hi)))
    probs.append(probs[0])
    edges = []
    for j in range(4):
        gap = arcs[j + 1][0] - arcs[j][1]
        top = arcs[j + 1][1] - arcs[j][0]
        demand(0 < gap <= top < Llo - 1, "twisted edge lies in the forbidden gap")
        edges.append(probs[j] * probs[j + 1] * d_lower(gap))
    tv = F(11, 1000)
    perturbed = 2 * min(
        (probs[j] - tv) * (probs[j + 1] - tv) * d_lower(arcs[j + 1][0] - arcs[j][1])
        for j in range(4)
    )
    demand(
        min(probs) > tv and 2 * (1 - r1.sinc_at_mode(1)) / (1 - perturbed) > F("2.435"),
        "robust total-variation obstruction",
    )
    deficit = r1.down(2 * min(edges))
    # D=1-2(1-sinc(theta))/c >= deficit.
    cost = r1.down(2 * (1 - r1.sinc_at_mode(1)) / (1 - deficit))
    demand(cost > F("2.4375"), "double-cover obstruction")
    if verbose:
        print("Four-arc masses >=", *[str(p) for p in probs[:4]])
        print("Every lift of the frozen circle witness requires cost > 2.4375;", cost)
    return cost


def winding_flow(masses, period, bins):
    """Integer lower bound on D from disjoint ordered cell-pair events."""
    from collections import deque

    Llo, Lhi = period
    scale = 10**14
    graph = [{} for _ in range(2 * bins)]

    def connect(i, j, c):
        if c:
            graph[i][j] = c
            graph[j][i] = c

    geoms = {}
    for lag in range(1, bins):
        wrapped = lag > bins // 2
        k = min(lag, bins - lag)
        if k <= 1 or (k + 1) * Lhi / bins >= Llo - 1:
            continue
        geoms[lag] = (wrapped, d_lower((k - 1) * Llo / bins))
    for i, pi in enumerate(masses):
        for j in range(i + 1, bins):
            edge = geoms.get(j - i)
            if edge is None:
                continue
            twist, d = edge
            cap = int(scale * pi * masses[j] * d)
            for sheet in (0, 1):
                connect(i + sheet * bins, j + (sheet ^ twist) * bins, cap)
    # Each augmentation constructs a feasible s-t flow in an undirected
    # network. Its value alone bounds every admissible cut from below.
    original = [dict(row) for row in graph]
    source = max(range(bins), key=masses.__getitem__)
    sink = source + bins
    total = 0
    while True:
        level = [-1] * (2 * bins)
        level[source] = 0
        queue = deque([source])
        while queue:
            u = queue.popleft()
            for v, cap in graph[u].items():
                if cap and level[v] < 0:
                    level[v] = level[u] + 1
                    queue.append(v)
        if level[sink] < 0:
            break
        it = [iter(a) for a in graph]

        def augment(u, avail):
            if u == sink:
                return avail
            for v in it[u]:
                cap = graph[u][v]
                if cap and level[v] == level[u] + 1:
                    sent = augment(v, min(cap, avail))
                    if sent:
                        graph[u][v] -= sent
                        graph[v][u] += sent
                        return sent
            return 0

        # The iterator may skip leftover capacity after a successful push.
        # A fresh level graph restores it on the next pass.
        while sent := augment(source, scale):
            total += sent
    reachable = {i for i, lev in enumerate(level) if lev >= 0}
    cut = sum(
        cap for i in reachable for j, cap in original[i].items() if j not in reachable
    )
    demand(cut == total, "flow certificate must match its cut")
    for i, neighbors in enumerate(original):
        carried = sum(cap - graph[i][j] for j, cap in neighbors.items())
        demand(
            carried == (total if i == source else -total if i == sink else 0),
            "flow conservation",
        )
        demand(
            all(
                0 <= graph[i][j] <= 2 * cap and graph[i][j] + graph[j][i] == 2 * cap
                for j, cap in neighbors.items()
            ),
            "undirected capacity",
        )
    return F(total, scale)


def flow_checks(weights, real):
    hlo, hhi = r1.certify_period()
    llo, lhi = 2 * hlo, 2 * hhi
    n = len(weights)
    bins = 256
    atom = 623141788
    w = n // bins
    demand(w * bins == n, "whole-cell coarse partition")
    norm = atom + lhi * sum(weights) / n
    masses = [
        r1.down(
            (llo * sum(weights[i * w : (i + 1) * w]) / n + (atom if i == 0 else 0))
            / norm
        )
        for i in range(bins)
    ]
    e = winding_flow(masses, (llo, lhi), bins)
    c = r1.down(2 * (1 - r1.sinc_at_mode(1)) / (1 - e))
    demand(c > F("2.4503331759"), "network lift threshold")
    print("Network lower bound for all lifts:", c, "(required deficit", e, ")")
    # The real witness is on [0,1]. Giving positive mass to EVERY bin
    # reaching that interval is a stronger test of the zero-cut control.
    active = [int(i * llo / bins <= 1) for i in range(bins)]
    demand(min(real) >= 0 and len(real) == 16385, "spline input")
    demand(
        winding_flow([F(i, sum(active)) for i in active], (llo, lhi), bins) == 0,
        "a genuine one-sheet lift must survive",
    )
    return c


def score_witnesses(data):
    from primal_explore import certify, circle_witness
    from verify_r1 import audit_modes

    h = data["real"]
    k = len(h) - 1
    require_cost = UNIVERSAL
    hcost = certify(h, 626600000)
    require_real = F(872156329865685544009814643, 357913939997277214408474624)
    demand(
        hcost == require_real and require_cost < hcost < F("2.436776645"),
        "real spline full-lag score",
    )
    hslack = audit_modes(
        [x + y for x, y in zip(h, h[1:])], 2 * k * 626600000, F(1), F(1), hcost
    )
    c, slack = circle_witness(131072, data["circle"])
    demand(
        slack > F(".0000754") and hslack > F(".0007987"), "both actual Fourier controls"
    )
    demand(require_cost < c < F("2.434654377"), "short-circle witness full-lag score")
    print("Both frozen primal arrays passed at every lag.", flush=True)


def finite_controls(c):
    # The R1 fixtures use the module's value C when testing each small
    # ruler, including an outlier of distance 10^18. Override it in
    # memory only for this direct replay at the new threshold.
    previous = r1.C
    try:
        r1.C = c
        r1.check_finite()
    finally:
        r1.C = previous
    demand(F(360**2, 49109) > c, "AlphaEvolve ratio at R2")
    # Positive and negative controls for the twisted graph, independent of
    # splines: a four-quarter cycle, then the same measure on three poles.
    bins = 64
    period = tuple(2 * x for x in r1.certify_period())
    p = [F(int(i % 16 == 0), 4) for i in range(bins)]
    demand(winding_flow(p, period, bins) > 0, "occupied cycle")
    p[16] = F(0)
    p[0] += F(1, 4)
    demand(winding_flow(p, period, bins) == 0, "broken cycle")


UNIVERSAL = F("2.4344805")
CONDITIONAL = F("2.43466")


def certify_maxima(c, factor, r, pole=F(0), majorize=False):
    from maximum_r2 import Maximum
    from arc_majorant_r2 import majorants

    cells = 0
    for i in range(50):
        left, right = F(i, 50), F(i + 1, 50)
        polys = majorants(c, right) if majorize else ()
        cells += Maximum(c, factor, r, left, right, pole, polys).prove()
    scope = (
        "all measures on the short circle"
        if factor == 2
        else f"doubled circle with antipodal mass <= {pole}"
    )
    print(f"Excluded {c} for {scope} ({cells} peak/variance boxes).", flush=True)


def main():
    from moments_r2 import finite_moments, split_atom_check

    r1.certify_period()
    certify_maxima(F("2.4344798"), 2, F(".0099"))
    certify_maxima(UNIVERSAL, 2, F(".0101"), majorize=True)
    certify_maxima(CONDITIONAL, 1, F(".035"))
    certify_maxima(F("2.4345"), 1, F(".023"), F(".003"))
    certify_maxima(F("2.4346544"), 1, F(".035"), F(".0001"))
    finite_moments()
    split_atom_check()
    data = json.loads(
        gzip.decompress(
            Path(__file__).with_name("r1_primal_witnesses.json.gz").read_bytes()
        )
    )
    winding_certificate(data["circle"])
    flow_checks(data["circle"], data["real"])
    finite_controls(UNIVERSAL)
    score_witnesses(data)
    print(
        f"Universal result: |A|^2 > ({UNIVERSAL}) n; C_1c <= {1 / UNIVERSAL}.",
        flush=True,
    )


if __name__ == "__main__":
    main()
