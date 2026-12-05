"""Exact scalar certificate for the packing and projection proof in R1_PROOF.md."""
from fractions import Fraction as F

ZERO, ONE = F(0), F(1)
X_MAX = F(1817121, 1000000)
S_MAX = F(2154701, 1000000)
BOUND = F(247777, 62500)


def d(m):
    return F(1, 4) + 3 * (m - F(1, 2)) ** 2


def excluded(slo, shi, mlo, mhi, target):
    """Prove the box infeasible or too narrow, by outward rational bounds."""
    peak = F(1, 2) + 1 / (6 * slo)
    m = min(mhi, max(mlo, peak))
    q = m - slo * d(m)  # maximum of m - slo*d(m) on this interval
    if q < 0:
        return True
    lower_x = target - shi
    if lower_x > X_MAX:
        return True
    if mlo <= F(1, 2):
        return False
    p = q / (slo * (2 * mlo - 1))
    gap = 1 - mhi - p
    if gap <= 0:
        return False
    error = (3*q + max(ZERO, 1 - 3*slo*(2*mlo-1))*p) / gap
    if error >= 1:
        return False
    section = min(ONE, 3*mhi*shi/(4*(1-error)))
    volume = 1 - (2-lower_x)*(1-section)
    return lower_x**3 > 6*volume


def verify(target=BOUND, depth_limit=36):
    if not (0 < X_MAX < 2 and X_MAX**3 > 6):
        raise ValueError("invalid cubic root bracket")
    if not (S_MAX > 1 and 3*(S_MAX-1)**2 > 4):
        raise ValueError("invalid planar root bracket")
    if not (2 < target - X_MAX < S_MAX < target and (target - S_MAX)**2 > 2):
        raise ValueError("invalid hard-case interval")
    # Rectangles are split exactly at rational midpoints.
    stack = [(target-X_MAX, S_MAX, F(1, 2), ONE, 0)]
    visited = 0
    while stack:
        sl, sh, ml, mh, depth = stack.pop()
        visited += 1
        if excluded(sl, sh, ml, mh, target):
            continue
        if depth >= depth_limit:
            raise ValueError(f"unresolved box s=[{sl},{sh}], m=[{ml},{mh}]")
        if (sh-sl)*4 >= mh-ml:
            mid = (sl+sh)/2
            stack.extend(((sl, mid, ml, mh, depth+1), (mid, sh, ml, mh, depth+1)))
        else:
            mid = (ml+mh)/2
            stack.extend(((sl, sh, ml, mid, depth+1), (sl, sh, mid, mh, depth+1)))
    return visited


if __name__ == "__main__":
    boxes = verify()
    # Strict comparison to the exact ACMS expression, not just its rounded label.
    old_planar_lo, old_cubic_lo = F(215470053, 10**8), F(181712059, 10**8)
    assert 3*(old_planar_lo-1)**2 < 4 and old_cubic_lo**3 < 6
    assert old_planar_lo + old_cubic_lo - BOUND > F(7389, 10**6)
    assert F(3972, 1000)-BOUND == F(7568, 10**6)
    assert BOUND > 2 and (BOUND-2)**2 > 2
    # A feasible point of the scalar relaxation at width > 3.95.
    m, x = F(58, 100), F(9, 5)
    s = m / d(m)
    section = 3*m*s/4
    assert 2 < s < S_MAX and section < 1 and x+s > F(395, 100)
    assert x**3 < 6*(1-(2-x)*(1-section))
    print(f"Flt(3) <= {BOUND}; certified {boxes} exact rational boxes")
