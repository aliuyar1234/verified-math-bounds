"""Resolve a physical quantity with one coordinate per factor orientation."""


def index(table, name, side):
    indices = table[name]
    expected = 1 if name in ("x", "y") or name.startswith("cell_") else 2
    if len(indices) != expected or not 0 <= side < expected:
        raise ValueError(
            f"{name} has {len(indices)} coordinates, expected {expected} for orientation {side}"
        )
    return indices[side]
