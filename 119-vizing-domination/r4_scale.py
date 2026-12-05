"""Equivalent bounded-coefficient matrix for finding robust box duals."""

from r3_compact import compact


def scaled(m):
    p = compact(m, keep_t=False)
    for i, row in enumerate(p.rows):
        norm = max(abs(v) for j, v in row.items() if j >= 0)
        if norm != 1:
            p.rows[i] = {j: c / norm for j, c in row.items()}
    return p
