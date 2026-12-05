"""Evaluate exact affine rows and check rational coordinate assignments."""


def evaluate(row, values):
    return sum(c * (1 if i < 0 else values[i]) for i, c in row.items())


def check(model, values):
    if len(model.names) != len(values):
        raise AssertionError(("coordinate count", len(model.names), len(values)))
    for i, (v, (lo, hi)) in enumerate(zip(values, model.bounds)):
        if not lo <= v <= hi:
            raise AssertionError(("bound", i, model.names[i], lo, v, hi))
    for j, row in enumerate(model.rows):
        if evaluate(row, values) < 0:
            raise AssertionError(("row", j, evaluate(row, values)))
