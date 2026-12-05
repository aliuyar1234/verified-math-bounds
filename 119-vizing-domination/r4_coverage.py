"""Check that closed rational rectangles cover the triangular packing-ratio band."""

from fractions import Fraction


def verify(rectangles, target, min_packing=Fraction(0), larger_floor=Fraction(0)):
    if not 0 <= min_packing < target:
        raise ValueError("invalid packing-ratio domain")
    excess = 3 * target - 2
    if not 0 <= larger_floor < target:
        raise ValueError("invalid larger packing ratio")
    cuts = {min_packing, target}
    for left, right, _, _ in rectangles:
        cuts.update(x for x in (left, right) if min_packing < x < target)
    cuts = sorted(cuts)
    for left, right in zip(cuts, cuts[1:]):
        required = min(target, right + excess)
        covered = max(left, larger_floor)
        if required < covered:
            continue
        intervals = sorted(
            (bottom, top)
            for x0, x1, bottom, top in rectangles
            if x0 <= left and right <= x1 and top >= left
        )
        for bottom, top in intervals:
            if bottom > covered:
                break
            covered = max(covered, top)
            if covered >= required:
                break
        if covered < required:
            raise ArithmeticError(
                "uncovered packing-ratio slab", left, right, covered, required
            )
    return len(cuts) - 1
