"""Feed graph counts in both orientations through the actual overlap and split-row builders."""

from collections import defaultdict, deque
from fractions import Fraction as F
from functools import lru_cache
from r1_stress import bits, covered
from r2_certificates import Expr
from r3_bins import edges


def physical(G, H, rows, typ, vals, rem, touch, bad, counts, phi, phiW, rW, bins, hou):
    k, l = G.k, H.k
    p, s = H.u, len(H.parts)
    M = k * l
    z = p + s - l
    fields = defaultdict(F)
    aux = defaultdict(list)
    other = {"rhoW": F(rW, l), "phi": F(phi, l), "phiW": F(phiW, l)}
    fields.update(f=F(s, l), z=F(z, l), L=F(l + p + z, 2 * l))
    full = [counts(row)[5] for row in rows]
    W = [counts(row)[6] for row in rows]
    from r3_stress import local_phi

    local = [local_phi(H.G, H.W & ~covered(H.G, row)) for row in rows]
    costs = [
        2 * d + sum(typ[j][3] for j in bits(G.G[i] ^ (1 << i))) - (2 * l - p)
        for i, (*_, d) in enumerate(typ)
    ]
    v = vals

    def S(q, idx, scale=M):
        return F(sum(q[i] for i in idx), scale)

    def moment(q, col, idx):
        return F(sum(q[i] * col[i] for i in idx), M * l)

    allrows = range(len(rows))
    tokens = list(zip(*typ))
    A, B, ww, _ = tokens
    over = [ww[i] - touch[i] for i in allrows]
    dup = [B[i] - v["b"][i] for i in allrows]
    C = [B[i] + ww[i] - rem[i] for i in allrows]
    loss = [rem[i] - v["p"][i] for i in allrows]
    for key, vector in [
        ("a", A),
        ("b", B),
        ("w", ww),
        ("dup", dup),
        ("O", over),
        ("I", v["i"]),
        ("bs", v["v"]),
        ("S", v["p"]),
        ("S3", v["r"]),
        ("S4", v["s"]),
        ("iso", v["e"]),
        ("Y", v["Y"]),
    ]:
        fields[key] = S(vector, allrows)
    fields["iso_degree"] = moment(v["e"], tokens[3], allrows)
    fields["iso_w"] = moment(v["e"], ww, allrows)
    fields["az"] = moment(A, touch, allrows)
    fields["zw"] = moment(touch, ww, allrows)
    for q, key in ((3, "r"), (4, "s")):
        fields["P" + str(q)] = moment(v[key], tokens[3], allrows)
        for pos, n in enumerate("abw"):
            fields["P" + n + str(q)] = moment(v[key], tokens[pos], allrows)
    for a in v:
        for b in v:
            fields["r4_moment_" + a + b] = moment(v[a], v[b], allrows)
    errs = {"C": C, "D": dup, "O": over, "B": bad, "L": loss}
    for a in v:
        for b, vec in errs.items():
            fields["r4_moment_" + a + b] = moment(v[a], vec, allrows)
    for t in "ieY":
        fields["r4_family_" + t + "B"] = moment(v[t], costs, allrows)
    cuts = edges(bins)
    groups = defaultdict(list)
    for i in allrows:
        c = "a" if G.P >> i & 1 else "w" if G.W >> i & 1 else "b"
        j = next(j for j, hi in enumerate(cuts[1:]) if v["p"][i] <= hi * l)
        groups[c, j].append(i)
    for c in "abw":
        for j in range(bins + 1):
            idx = groups[c, j]
            stem = f"bin_{c}{j}_"
            new = "r4_" + stem
            for key, vec in [
                ("a", A),
                ("b", B),
                ("w", ww),
                ("C", C),
                ("O", over),
                ("dup", dup),
                ("bad", bad),
                ("inc", v["i"]),
                ("loss", loss),
            ]:
                fields[stem + key] = S(vec, idx)
            fields[stem + "zw"] = moment(touch, ww, idx)
            if c == "a" or j:
                fields[stem + "N"] = F(len(idx), k)
            for tag in ("p", "v", "e", "Y", "i"):
                q = v[tag]
                pre = stem + "inc" if tag == "i" else new + ("P" if tag == "p" else tag)
                for pos in range(3):
                    fields[pre + "abw"[pos]] = moment(q, tokens[pos], idx)
                if tag in ("e", "Y", "v"):
                    fields[new + tag] = S(q, idx)
                    fields[new + tag + "full"] = moment(q, full, idx)
                    fields[new + tag + "Wmiss"] = moment(q, W, idx)
            fields[new + "incfull"] = moment(v["i"], full, idx)
            fields[new + "incw"] = moment(v["i"], W, idx)
            for tag, key in [
                ("p", "core"),
                ("m", "mu"),
                ("i", "inc"),
                ("e", "e"),
                ("Y", "Y"),
                ("v", "v"),
            ]:
                q = v[tag]
                if tag == "m":
                    fields[stem + "phi"] = S(q, idx)
                    for pos, tok in enumerate("abw"):
                        fields[stem + "mu" + tok] = moment(q, tokens[pos], idx)
                fields[new + key + "full"] = moment(q, full, idx)
                fields[new + key + ("Wmiss" if tag in ("e", "Y", "v") else "w")] = (
                    moment(q, W, idx)
                )
                fields[new + key + "fullcredit"] = (phi / l) * S(q, idx)
                fields[new + key + "wcredit"] = moment(q, local, idx)
            for q, key in ((3, "r"), (4, "s")):
                pre = "r4_deep_" + stem + str(q)
                aux[pre + "S"].append(S(v[key], idx))
                for pos, n in enumerate("abw"):
                    aux[pre + n].append(moment(v[key], tokens[pos], idx))
                aux[pre + "F"].append(moment(v[key], full, idx))
                aux[pre + "W"].append(moment(v[key], W, idx))
            from r4_local_moments import RAW, ERRORS

            for n, a in enumerate(RAW):
                for b in RAW[n:] + ERRORS:
                    vec = v[b] if b in RAW else errs[b]
                    aux["r4_local_" + stem + a + b].append(moment(v[a], vec, idx))
            low = [min(z, i) for i in v["i"]]
            high = [a - b for a, b in zip(v["i"], low)]
            aux["r4_excess_mass"].append(S(high, idx))
            for pos, tag in enumerate("abw"):
                aux["r4_excess_low_" + tag].append(moment(low, tokens[pos], idx))
            for q in (low, high):
                for miss in (full, W):
                    aux["r4_excess_miss"].append(moment(q, miss, idx))
                aux["r4_partition_cost_i"].append(moment(q, costs, idx))
            for tag in "eY":
                aux["r4_partition_cost_" + tag].append(moment(v[tag], costs, idx))
    fields.update(hou[0])
    aux.update(hou[1])
    return fields, other, aux, hou[2]


@lru_cache(maxsize=2)
def schema(bins):
    from r4_model import make

    q = F(3, 10)
    return tuple(make((q,) * 4, F(7, 10), bins=bins, layers=4).names)


def verify(first, second, x, y, bins):
    from r4_overlap import add as overlap
    from r4_excess import add as excess

    facts = [first[0], second[0]]
    facts[0].update(second[1])
    facts[1].update(first[1])
    seq = {n: deque(first[2][n] + second[2][n]) for n in first[2]}

    class Bounds(list):
        def __getitem__(self, i):
            v = super().__getitem__(i)
            if v is None:
                raise KeyError(("missing actual graph count", names[i]))
            return v

    names = list(schema(bins))

    class Rows:
        def __init__(self):
            self.names = names
            self.bounds = Bounds()
            self.checked = 0
            seen = defaultdict(int)
            for n in self.names:
                if n in ("x", "y"):
                    v = x if n == "x" else y
                elif n == "t":
                    v = sum(facts[0][q] for q in "abw")
                elif n in first[3]:
                    v = first[3][n]
                elif n in facts[0] and seen[n] < 2:
                    v = facts[seen[n]][n]
                else:
                    v = None
                self.bounds.append((v, v) if v is not None else None)
                seen[n] += 1
            for n in facts[0]:
                if n.startswith("r4_moment_"):
                    continue
                if seen[n] != 2:
                    raise ValueError(("ambiguous physical coordinate", n, seen[n]))

        def var(self, n, lo, hi):
            v = seq[n].popleft()
            if not lo <= v <= hi:
                raise ValueError(("graph coordinate bound", n, lo, v, hi))
            self.names.append(n)
            self.bounds.append((v, v))
            return Expr(self, {len(self.names) - 1: F(1)}, v, v)

        def equal(self, l, r):
            self.ge(l, r)
            self.ge(r, l)

        def ge(self, l, r=0):
            a = l.lo if isinstance(l, Expr) else l
            b = r.lo if isinstance(r, Expr) else r
            if a < b:
                raise ArithmeticError(("graph row", self.checked, a, b))
            self.checked += 1

    m = Rows()
    overlap(m, bins)
    excess(m, bins, partitions=True)
    from r4_slopes import add as ranks
    from r4_missing import add as actual

    ranks(m, bins)
    actual(m, bins)
    from r4_hou import add as hou

    hou(m, bins, 4)
    from r4_local_moments import add as local_moments

    local_moments(m, bins)
    from r4_deep_bins import add as deep

    deep(m, bins)
    from r4_row_products import add as products

    products(m, bins)
    if any(seq.values()):
        raise ValueError("unused graph counts")
    nontrivial = sum(
        f[n] != f[n[:-1] + "Wmiss"]
        for f in facts
        for n in f
        if n.startswith("r4_bin_") and n.endswith(("_ew", "_Yw", "_vw"))
    )
    return m.checked, nontrivial
