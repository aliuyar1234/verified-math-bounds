"""Export every R2 integer upper-bound comparison with its original threshold."""

from dataclasses import dataclass
from fractions import Fraction
import gzip
import json
from pathlib import Path
import sys

from export_pilots import ROOT, cert, literal


@dataclass
class Check:
    case: str
    event: int
    operation: str
    form: int
    sign: int
    endpoint: int
    bounds: int
    weights: list
    obj: tuple
    expected: int
    threshold: int


def read_trace():
    with gzip.open(ROOT / "r2_proofs.json.gz", "rt") as f:
        data = json.load(f)
    records, rows, boxes = [], {}, {}
    targets = {}
    for case, events in [*data["partial"].items(), ("core", data["core"])]:
        for evnum, ev in enumerate(events):
            if ev[0] == "end":
                targets[id(ev[-1])] = (case, evnum, "end", 0, 0, 0)
            elif ev[0] == "bound":
                for k, sign, b, dual in ev[-1]:
                    targets[id(dual)] = (case, evnum, "bound", k, sign, b)

    def register(m, matrix, dual, ob, expected, core):
        case, evnum, op, k, sign, endpoint = targets[id(dual)]
        grid = cert.G if core else cert.GRID
        ws = []
        for i, w in zip(dual[::2], dual[1::2]):
            terms, b = matrix[i]
            key = (b * grid, tuple(sorted(terms)))
            ws.append((rows.setdefault(key, len(rows)), w))
        ob = ob or {}
        if core:
            coeffs = tuple(
                sorted(
                    (i, cert.ceil(Fraction(a) * cert.A) * cert.D)
                    for i, a in ob.items()
                    if i >= 0
                )
            )
            const = cert.ceil(Fraction(ob.get(-1, 0)) * cert.A) * cert.D * grid
            limit = sign * endpoint * cert.A * cert.D
        else:
            terms, err = cert.integer_row({j: -a for j, a in ob.items()}, 0)
            coeffs = tuple((j, -a * cert.WEIGHT) for j, a in terms)
            const = err * cert.WEIGHT * grid
            limit = (
                (Fraction(sign * endpoint, grid) - sign * m.apex[k][0])
                * cert.SCALE
                * cert.WEIGHT
                * grid
            ).__floor__()
        if op == "end":
            limit = -1
        assert expected <= limit
        bs = tuple(m.ibounds)
        idx = boxes.setdefault(bs, len(boxes))
        records.append(
            Check(
                case,
                evnum,
                op,
                k,
                sign,
                endpoint,
                idx,
                ws,
                (const, coeffs),
                expected,
                limit,
            )
        )

    class Model(cert.Model):
        def upper(self, matrix, dual, objective=None):
            ans = super().upper(matrix, dual, objective)
            register(self, matrix, dual, objective, ans, False)
            return ans

    class Core(cert.Core):
        def upper(self, matrix, dual, ob):
            ans = super().upper(matrix, dual, ob)
            register(self, matrix, dual, ob, ans, True)
            return ans

    cert.Model = Model
    stats = [0, 0]
    for case, events in sorted(data["partial"].items()):
        cert.verify_vertical(tuple(map(int, case.split(","))), events, stats)
    core = Core(data["skip"], cert.T, data["core_grid"], cert.REFERENCE)
    ct, checks = cert.verify_core(core, data["core"])
    assert (ct + stats[0], checks + stats[1], len(records)) == (110, 9266, 9266)
    return list(rows), list(boxes), records


def row_text(row):
    rhs, terms = row
    return (
        f"(sparseRow {literal(rhs)} [" + ",".join(f"({i},{a})" for i, a in terms) + "])"
    )


def tree(lo, hi, leaf):
    if hi - lo == 1:
        return leaf(lo)
    mid = (lo + hi) // 2
    return f"(.branch {mid} {tree(lo, mid, leaf)} {tree(mid, hi, leaf)})"


def box_text(box):
    return "[" + ", ".join(f"({a},{b})" for a, b in box) + "]"


def packed(ws, indices):
    v = 0
    for i, w in reversed(ws):
        j = indices[i]
        assert 0 <= j < 2**16 and 0 < w < 2**40
        v = (v << 56) + (w << 16) + j
    return hex(v)


def checks_text(rs, indices, bank="rows"):
    out = []
    for i, r in enumerate(rs):
        out.extend(
            [
                f"-- {r.case} event {r.event}, {r.operation}.",
                f"theorem check{i:03d} : check {bank} box{r.bounds} {len(r.weights)} {packed(r.weights, indices)}",
                f"    {row_text(r.obj)} {literal(r.expected)} {literal(r.threshold)} = true := by decide +kernel",
                "",
            ]
        )
    return "\n".join(out)


def make_pilot(rows, boxes, records):
    core = [r for r in records if r.case == "core"]
    rs = [
        next(r for r in records if r.case == "1,7"),
        *core[:5],
        next(r for r in core if r.operation == "end"),
    ]
    used = sorted({i for r in rs for i, _ in r.weights})
    indices = {i: j for j, i in enumerate(used)}
    body = "import AmbidextrousSofa.RadixData\n\nnamespace AmbidextrousSofa.Radix.Pilot\n\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0\n"
    body += (
        "def rows : Bank := "
        + tree(0, len(used), lambda j: f"(.leaf {row_text(rows[used[j]])})")
        + "\n"
    )
    for b in sorted({r.bounds for r in rs}):
        body += f"def box{b} : List (Int × Int) := {box_text(boxes[b])}\n"
    body += "\n" + checks_text(rs, indices) + "\nend AmbidextrousSofa.Radix.Pilot\n"
    path = Path("/tmp/track134-packed/PackedPilot.lean")
    path.parent.mkdir(exist_ok=True)
    path.write_text(body)
    print(
        f"{len(used)} active rows; {len(rs)} checks; {path.stat().st_size} bytes",
        flush=True,
    )


def export_all(rows, boxes, records):
    directory = ROOT / "lean/AmbidextrousSofa/IntegerChecks"
    directory.mkdir(exist_ok=True)
    each = 512
    ngroups = (len(rows) + each - 1) // each
    imports = []
    for group in range(ngroups):
        lo, hi = group * each, min(len(rows), (group + 1) * each)
        name = f"Rows{group:02d}"
        imports.append(f"import AmbidextrousSofa.IntegerChecks.{name}")
        body = "import AmbidextrousSofa.RadixData\n\nnamespace AmbidextrousSofa.IntegerChecks\nopen Radix\n\n"
        # Intermediate declarations bound elaboration depth and keep lookups cheap.
        blocks = []
        for j in range(lo, hi, 16):
            var = f"b{j}"
            body += (
                f"private def {var} : Bank := "
                + tree(j, min(hi, j + 16), lambda k: f"(.leaf {row_text(rows[k])})")
                + "\n"
            )
            blocks.append(var)

        def block_tree(a, b):
            if b - a == 1:
                return blocks[a]
            m = (a + b) // 2
            return f"(.branch {lo + 16 * m} {block_tree(a, m)} {block_tree(m, b)})"

        body += (
            f"\ndef table{group:02d} : Bank := "
            + block_tree(0, len(blocks))
            + "\n\nend AmbidextrousSofa.IntegerChecks\n"
        )
        (directory / f"{name}.lean").write_text(body)

    def root_tree(a, b):
        if b - a == 1:
            return f"table{a:02d}"
        m = (a + b) // 2
        return f"(.branch {each * m} {root_tree(a, m)} {root_tree(m, b)})"

    body = (
        "\n".join(imports)
        + "\n\nnamespace AmbidextrousSofa.IntegerChecks\nopen Radix\n\n"
    )
    body += (
        "def rows : Bank := "
        + root_tree(0, ngroups)
        + "\n\nset_option maxRecDepth 8192\n"
    )
    for i, box in enumerate(boxes):
        body += f"def box{i} : List (Int × Int) := {box_text(box)}\n"
    body += "\nend AmbidextrousSofa.IntegerChecks\n"
    (directory / "Tables.lean").write_text(body)
    identity = range(len(rows))
    imports = []
    groups = []
    for i in range(0, len(records), 64):
        name = f"Checks{i // 64:03d}"
        groups.append(name)
        imports.append(f"import AmbidextrousSofa.IntegerChecks.{name}")
        previous = f"Checks{i // 64 - 6:03d}" if i // 64 >= 6 else "Tables"
        body = f"import AmbidextrousSofa.IntegerChecks.{previous}\n\n"
        body += f"namespace AmbidextrousSofa.IntegerChecks.{name}\nopen Radix\n"
        body += "set_option maxRecDepth 8192\nset_option maxHeartbeats 0\n\n"
        rs = records[i : i + 64]
        for j, r in enumerate(rs):
            case = (
                64
                if r.case == "core"
                else sum(a * b for a, b in zip(map(int, r.case.split(",")), (8, 1)))
            )
            body += f"-- {r.case} event {r.event}, {r.operation}.\n"
            body += f"def record{j:03d} : Record := ⟨{case},{r.event},{r.form},{r.sign},{r.endpoint},box{r.bounds},"
            body += f"{len(r.weights)},{packed(r.weights, identity)},{row_text(r.obj)},{r.expected},{r.threshold}⟩\n"
            body += f"theorem check{j:03d} : record{j:03d}.passes rows = true := by decide +kernel\n\n"
        body += (
            "def records : List Record := ["
            + ",".join(f"record{j:03d}" for j in range(len(rs)))
            + "]\n"
        )
        body += f"theorem number : records.length = {len(rs)} := rfl\n"
        body += "theorem passed : records.all (fun r => r.passes rows) = true := by\n"
        body += (
            "  simp only [records,List.all_cons,List.all_nil,Bool.true_and,"
            + ", ".join(f"check{j:03d}" for j in range(len(rs)))
            + "]\n"
        )
        body += f"\nend AmbidextrousSofa.IntegerChecks.{name}\n"
        (directory / f"{name}.lean").write_text(body)
    body = (
        "\n".join(imports)
        + "\n\nnamespace AmbidextrousSofa.IntegerChecks\nopen Radix\n"
    )
    body += "set_option maxRecDepth 16384\nset_option maxHeartbeats 0\n"
    body += (
        "def groups : List (List Record) := ["
        + ", ".join(n + ".records" for n in groups)
        + "]\n"
    )
    body += "theorem count : (groups.map List.length).sum = 9266 := by\n"
    body += (
        "  simp only [groups,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,"
        + ", ".join(n + ".number" for n in groups)
        + "]\n  decide +kernel\n"
    )
    body += "theorem passed : groups.all (fun rs => rs.all (fun r => r.passes rows)) = true := by\n"
    body += (
        "  simp only [groups,List.all_cons,List.all_nil,Bool.true_and,"
        + ", ".join(n + ".passed" for n in groups)
        + "]\n"
    )
    body += "\nend AmbidextrousSofa.IntegerChecks\n"
    (directory.parent / "IntegerChecks.lean").write_text(body)
    print(f"{ngroups} shared row tables, {len(imports)} check shards", flush=True)


def main():
    rows, boxes, records = read_trace()
    print("rows", len(rows), "boxes", len(boxes), "checks", len(records), flush=True)
    if "--all" in sys.argv:
        export_all(rows, boxes, records)
    else:
        make_pilot(rows, boxes, records)


if __name__ == "__main__":
    main()
