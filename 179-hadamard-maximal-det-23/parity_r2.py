"""An additional characteristic-two test of the compressed column moments."""

import sys

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run without -O")


def parity_moments(sizes, H, types):
    """Test linear combinations of the integer moments modulo two.

    For each type b, u_i = (s_r b_i - s_i b_r)/2 is integral.  The
    targets for u_i u_j over all columns follow from Z^T G Z.  Pack
    the F_2 system by rows, with the right-hand side in the low bit.
    """
    n = sum(sizes)
    r = next(i for i, size in enumerate(sizes) if size & 1)
    sr = sizes[r]
    masks = []
    for i, size in enumerate(sizes):
        bits = bytearray((len(types) + 7) // 8)
        for k, b in enumerate(types):
            t = sr * b[i] - size * b[r]
            assert t % 2 == 0
            bits[k // 8] |= ((t // 2) & 1) << (k % 8)
        masks.append(int.from_bytes(bits, "little"))

    def target(i, j):
        return sizes[i] * sizes[j] * H[i][j] + (i == j) * (n - 3) * sizes[i]

    # The number of columns is n, an odd integer.
    pivots = {len(types) + 1: (1 << (len(types) + 1)) - 1}
    for i, si in enumerate(sizes):
        for j in range(i + 1):
            sj = sizes[j]
            t = (
                sr * sr * target(i, j)
                - sr * si * target(r, j)
                - sr * sj * target(i, r)
                + si * sj * target(r, r)
            )
            if t % 4:
                return False
            row = ((masks[i] & masks[j]) << 1) | ((t // 4) & 1)
            while row > 1:
                b = row.bit_length()
                if b not in pivots:
                    pivots[b] = row
                    break
                row ^= pivots[b]
            if row == 1:
                return False
    return True


DENSE = (
    "S 668860416 0 205 62 199 59 26 42 69 133 3328 "
    "3584 1792 2816 53248 57344 28672 45056 851968 917504 458752 "
    "720896 7340032 3145728 5242880"
)


def check():
    from signs_r2 import decode, compress, compressed_inverse, packed_types, gram
    from verify_r2 import WITNESSES

    k, A = decode(23, DENSE)
    s, H, _ = compress(A)
    assert s == (1,) * 23 and k == 668860416
    R = compressed_inverse(s, H, k)
    types = [b for b, _ in packed_types(R, s, k)]
    assert len(types) == len(set(types)) == 7806
    assert not parity_moments(s, H, types)
    print("PARITY: 7806 column types, inconsistent modulo two", flush=True)
    for n, rows in WITNESSES.items():
        X = [[1 if x == "+" else -1 for x in line] for line in rows.splitlines()]
        X = [[v * (-1) ** r.count(-1) for v in r] for r in X]
        s, H, groups = compress(gram(X))
        types = [tuple(sum(col[i] for i in g) for g in groups) for col in zip(*X)]
        assert len(types) == n
        for i in range(len(s)):
            if s[i] % 2:
                p = [i] + [j for j in range(len(s)) if i != j]
                assert parity_moments(
                    [s[j] for j in p],
                    [[H[j][k] for k in p] for j in p],
                    [tuple(b[j] for j in p) for b in types],
                )
        print("PARITY: all odd reference classes of witness", n, "pass", flush=True)


if __name__ == "__main__":
    check()
