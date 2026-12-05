"""Reconstruct the physical source and the required brackets for every active core row."""

from pathlib import Path
from fractions import Fraction
import gzip
import json
import sys
from export_point_rows import read_bank
from export_references import load_source


def qt(q):
    q = Fraction(q)
    if q.denominator == 1:
        return f"({q.numerator})"
    return f"({q.numerator}/{q.denominator}:ℚ)"


def box(p):
    return f"⟨{p[0]},{p[1]}⟩"


def boolean(v):
    return str(v).lower()


def static_rules(model):
    tags = []
    for r in (False, True):
        for i in range(44):
            tags.append(f".cap {boolean(r)} {i}")
    for r in (False, True):
        ids = list(reversed(range(44))) if r else list(range(44))
        for i, j in zip(ids, ids[1:]):
            tags.extend(f".difference {k} {boolean(r)} {i} {j}" for k in range(3))
        for i, j, k in zip(ids, ids[1:], ids[2:]):
            tags.append(f".concave {boolean(r)} {i} {j} {k}")
    for r in (False, True):
        tags.extend(f".prefixCost {boolean(r)} {j}" for j in range(33))
    tags.append(".delta")
    for cell in range(12):
        for k in model.kept:
            for r in (False, True):
                tags.append(f".quarter {boolean(r)} {k} {cell}")
    tags.extend(f".ordinary {j}" for j in range(20, 62))
    assert len(tags) == len(model.rows)
    return [f".ordinary ({t})" for t in tags]


def walk(root):
    cert = load_source(root)
    raw = json.load(gzip.open(root / "r2_proofs.json.gz", "rt"))
    model = cert.Core(raw["skip"], cert.T, raw["core_grid"], cert.REFERENCE)
    bank = read_bank(root)
    grid = cert.G
    static = static_rules(model)
    original = model.initial()
    assert model.nf == 24 and len(original) == 30
    stream = iter(enumerate(raw["core"]))
    entries = {}
    static_by_id = {}
    for rule, (ts, rhs) in zip(static, model.rows):
        rid = bank.get((grid * rhs, tuple(sorted(ts))))
        if rid is not None:
            static_by_id[rid] = rule
    tree = []
    allrid = set()
    serial = sum(
        sum(len(s[3]) if s[0] == "bound" else 1 for s in evs)
        for evs in raw["partial"].values()
    )

    def visit(state):
        nonlocal serial
        event, (tag, *payload) = next(stream)
        if tag == "split":
            k, c = payload
            left = state.copy()
            right = state.copy()
            left[k] = (left[k][0], c)
            right[k] = (c, right[k][1])
            node = dict(event=event, tag=tag, box=state, key=k, cut=c)
            tree.append(node)
            node["left"] = visit(left)
            node["right"] = visit(right)
            return event
        proof = payload[0]
        used = set()
        records = [proof] if tag == "end" else [u[-1] for u in proof]
        for weights in records:
            used.update(weights[::2])
        matrix = model.matrix(state)
        refs = {}
        for j in sorted(used):
            ts, rhs = matrix[j]
            rid = bank[grid * rhs, tuple(sorted(ts))]
            if rid in static_by_id:
                rule = static_by_id[rid]
            elif j < len(static):
                rule = static[j]
            else:
                h = j - len(static)
                if h < 60:
                    k, lower = divmod(h, 2)
                    p = state[k]
                    p = (p[0], 1000000000) if lower else (-1000000000, p[1])
                    rule = f".band {k} {box(p)} {boolean(bool(lower))}"
                else:
                    h -= 60
                    H, d, z, ell, b, c = state[24:]
                    if h == 0:
                        rule = f".scalar (.delta {box(d)})"
                    elif h < 18:
                        w = Fraction(b[0] + c[0], grid) + Fraction(
                            (b[1] + c[1] - b[0] - c[0]) * (h - 1), 16 * grid
                        )
                        rule = f".scalar (.excess {box(b)} {box(c)} {qt(w)})"
                    elif h < 31:
                        v = Fraction(ell[0], grid) + Fraction(
                            (ell[1] - ell[0]) * (h - 18), 12 * grid
                        )
                        rule = f".scalar (.square {box(H)} {qt(v)})"
                    elif h < 33:
                        right = h == 32
                        q = (ell[0], 1000000000) if right else (-1000000000, ell[1])
                        rule = f".scalar (.product {box(z)} {box(q)} {boolean(right)})"
                    elif h < 39:
                        rule = f".ordinary (.plane {h - 33})"
                    else:
                        k, cj = divmod(h - 39, 60)
                        sortedpos = cj if cj < 18 else cj + 24 if cj < 36 else cj - 18
                        left_edge, right_edge = (model.wcells + model.extra_cells)[cj]
                        p = state[k]
                        if right_edge * grid <= p[0]:
                            p = ((right_edge * grid).__ceil__(), 1000000000)
                        elif p[1] <= left_edge * grid:
                            p = (-1000000000, (left_edge * grid).__floor__())
                        rule = f".cell {k} {sortedpos} {box(p)}"
            index = entries.setdefault((rid, rule), len(entries))
            refs[rid] = index
            allrid.add(rid)
        a = serial
        serial += len(records)
        node = dict(
            event=event,
            tag=tag,
            box=state,
            fromIndex=a,
            toIndex=serial,
            refs=list(refs.items()),
        )
        tree.append(node)
        if tag == "bound":
            nxt = state.copy()
            for k, sg, v, _ in proof:
                old_low, old_high = nxt[k]
                nxt[k] = (
                    (max(old_low, v), old_high)
                    if sg < 0
                    else (old_low, min(old_high, v))
                )
            node["next"] = visit(nxt)
        return event

    visit(original)
    assert next(stream, None) is None and serial == 9266
    print(
        len(entries),
        "source records for",
        len(allrid),
        "distinct bank rows across",
        len(tree),
        "core events",
        flush=True,
    )
    return list(entries), tree, original


def write(root, folder):
    rows, events, initial = walk(root)
    folder.mkdir(exist_ok=True, parents=True)
    size = 32
    chunks = [rows[i : i + size] for i in range(0, len(rows), size)]
    byfile = {}
    for k, data in enumerate(chunks):
        n = f"CoreCatalog{k:04}"
        out = f"\nnamespace AmbidextrousSofa.Radix.{n}\n\ndef entries : List CoreSource := [\n  "
        out += ",\n  ".join(f"⟨{j},{rule}⟩" for j, rule in data) + "]\n"
        out += "\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 16384 in\ntheorem valid : entries.all CoreSource.check=true := by decide +kernel\n"
        out += "\nend AmbidextrousSofa.Radix." + n + "\n"
        byfile.setdefault(f"Batch{k // 8:03}", []).append(out)
    for k, parts in byfile.items():
        (folder / f"{k}.lean").write_text(
            "import AmbidextrousSofa.CoreSource\n" + "".join(parts)
        )
    out = "".join(f"import AmbidextrousSofa.CoreTables.{k}\n" for k in byfile)
    out += (
        "\nnamespace AmbidextrousSofa.Radix\n\ndef coreGroups : List (List CoreSource) := [\n  "
        + ", ".join(f"CoreCatalog{i:04}.entries" for i in range(len(chunks)))
        + "]\n"
    )
    out += (
        "\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\ntheorem coreGroups_valid : coreGroups.all (fun r => r.all CoreSource.check)=true := by\n  simp only [coreGroups,List.all_cons,List.all_nil,Bool.and_eq_true]\n  exact ⟨"
        + ", ".join(f"CoreCatalog{i:04}.valid" for i in range(len(chunks)))
        + ", True.intro⟩\n\nend AmbidextrousSofa.Radix\n"
    )
    (folder.parent / "CoreTables.lean").write_text(out)


if __name__ == "__main__":
    write(Path(sys.argv[1]), Path(sys.argv[2]))
