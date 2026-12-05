"""Lossless compact storage for the rational integer proof operations."""

import base64, lzma


def integer(buf, x):
    if type(x) != int or x < 0:
        raise ValueError("invalid integer")
    while x >= 128:
        buf.append((x & 127) | 128)
        x >>= 7
    buf.append(x)


def pack(record):
    buf = bytearray()
    groups, end = record
    integer(buf, len(groups))
    for stage, ops in groups:
        code = stage.encode("ascii")
        integer(buf, len(code))
        buf.extend(code)
        if ops == ["empty"]:
            integer(buf, 0)
            continue
        integer(buf, 1 + len(ops))
        for op in ops:
            i, sgn, v = op[:3]
            integer(buf, 0 if i is None else i + 1)
            integer(buf, (sgn < 0) + 2 * (len(op) == 4))
            if len(op) == 4:
                n = op[3]
                integer(buf, 2 * n if n >= 0 else -2 * n - 1)
            integer(buf, len(v))
            counts = bytearray()
            for delta, c in v:
                integer(buf, delta)
                integer(counts, c)
            buf.extend(counts)
    integer(buf, int(end == "reject"))
    return "!" + base64.b85encode(lzma.compress(buf, preset=3)).decode()


def unpack(blob):
    if not isinstance(blob, str) or not blob.startswith("!"):
        raise ValueError("invalid proof encoding")
    src = iter(lzma.decompress(base64.b85decode(blob[1:])))

    def num():
        out = offset = 0
        for b in src:
            out |= (b & 127) << offset
            if b < 128:
                return out
            offset += 7
        raise ValueError("short proof")

    groups = []
    for _ in range(num()):
        stage = bytes(next(src) for _ in range(num())).decode("ascii")
        n = num()
        if n == 0:
            groups.append([stage, ["empty"]])
            continue
        ops = []
        for _ in range(n - 1):
            i, flags = num(), num()
            target = num() if flags & 2 else None
            if flags > 3:
                raise ValueError("invalid proof flags")
            count = num()
            deltas = [num() for _ in range(count)]
            v = [[j, num()] for j in deltas]
            op = [i - 1 if i else None, -1 if flags & 1 else 1, v]
            if target is not None:
                op.append(-(target // 2) - 1 if target % 2 else target // 2)
            ops.append(op)
        groups.append([stage, ops])
    end = num()
    if end not in (0, 1) or next(src, None) is not None:
        raise ValueError("invalid proof terminator")
    return [groups, "reject" if end else "split"]
