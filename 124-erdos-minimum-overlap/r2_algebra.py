"""Fixed-point integer Cholesky hints with exact Gershgorin verification."""

from math import isqrt


def require(test, message):
    if not test:
        raise ValueError(message)


def prove_int_pd(mat, den):
    import operator

    n = len(mat)
    require(den > 0 and n > 0 and all(len(r) == n for r in mat), "integer matrix shape")
    require(
        all(mat[i][j] == mat[j][i] for i in range(n) for j in range(i)),
        "integer matrix symmetry",
    )
    # Shift far below the deliberate spectral guard. Fixed-point truncation
    # errors are handled solely by the final integer inequalities.
    precision = 1 << 80
    Q2 = precision**2
    B = []
    allow = Q2 // (1 << 58)
    for i in range(n):
        row = []
        for j in range(i):
            z = (mat[i][j] * Q2) // den - sum(map(operator.mul, row, B[j]))
            row.append(z // B[j][j])
        z = (mat[i][i] * Q2) // den - allow - sum(x * x for x in row)
        require(z > 0, "nonpositive Cholesky pivot")
        row.append(isqrt(z))
        B.append(row)
    margins = []
    for i, row in enumerate(B):
        e = Q2 * mat[i][i] - den * sum(a * a for a in row)
        for j in range(n):
            if j == i:
                continue
            e -= abs(Q2 * mat[i][j] - den * sum(map(operator.mul, row, B[j])))
        require(e > 0, "integer Gershgorin margin")
        margins.append(e)
    return min(margins)
