"""Generate verified references for support differences, concavity, cross-turn coupling, and strips."""

from pathlib import Path
import gzip
import json
import sys
from export_point_rows import read_bank
from export_references import load_source


def rules(model):
    n = model.n
    poses = model.v
    tags = [None] * (44 + n + len(poses) * (2 + 2 * n))
    for side in (0, 1):
        for right in (False, True):
            order = []
            for j, (s, c, sn) in enumerate(poses):
                if s != side:
                    continue
                rate = c / sn if right else sn / c
                order.append((rate, j))
            order.sort()
            q = str(right).lower()
            for (_, a), (_, b) in zip(order, order[1:]):
                tags.extend(f".adjacent {t} {a} {b} {q}" for t in range(3))
            for (_, a), (_, b), (_, c) in zip(order, order[1:], order[2:]):
                tags.append(f".concave {a} {b} {c} {q}")
    for j, (side, *_) in enumerate(poses):
        for k, (other, *_) in enumerate(poses):
            if side == 0 and other == 1:
                tags.extend([f".opposite {j} {k} false", f".opposite {j} {k} true"])
    for used, exit in ((model.m, "false"), (model.e, "true")):
        if used:
            for i in range(n):
                tags.extend([f".strip {i} {exit} false", f".strip {i} {exit} true"])
    assert len(tags) == len(model.rows)
    return tags


def export(root, folder):
    cert = load_source(root)
    bank = read_bank(root)
    raw = json.load(gzip.open(root / "r2_proofs.json.gz", "rt"))
    rows = []
    unique = set()
    for case, events in sorted(raw["partial"].items()):
        m, e = map(int, case.split(","))
        grids = {}
        for ev in events:
            if ev[0] == "split":
                continue
            _, level, n, proof = ev
            if (level, n) not in grids:
                model = cert.Model(m, e, n, cert.PARTIAL_LEVELS[level])
                grids[level, n] = model, rules(model), set()
            model, tags, used = grids[level, n]
            for weights in [proof] if ev[0] == "end" else [u[-1] for u in proof]:
                used.update(weights[::2])
        for (level, n), (model, tags, used) in grids.items():
            for j in sorted(used):
                if j >= len(tags) or not tags[j]:
                    continue
                ts, r = model.rows[j]
                b = bank[r * cert.GRID, tuple(sorted(ts))]
                rows.append((b, m, e, level, n, tags[j]))
                unique.add(b)
    print(
        f"{len(rows)} context-specific active rows, {len(unique)} distinct bank rows",
        flush=True,
    )
    folder.mkdir(exist_ok=True, parents=True)
    chunks = [rows[i : i + 80] for i in range(0, len(rows), 80)]
    groups = {}
    for k, chunk in enumerate(chunks):
        n = f"Coupling{k:03}"
        out = f"\nnamespace AmbidextrousSofa.Radix.{n}\n\ndef entries : List SourceOther := [\n  "
        out += ",\n  ".join(
            f"⟨{b},{m},{e},⟨{level},{cells}⟩,{rule}⟩"
            for b, m, e, level, cells, rule in chunk
        )
        out += (
            "]\n\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\ntheorem valid : entries.all SourceOther.check=true := by decide +kernel\n\nend AmbidextrousSofa.Radix."
            + n
            + "\n"
        )
        groups.setdefault(f"Batch{k // 8:02}", []).append(out)
    for k, sections in groups.items():
        (folder / f"{k}.lean").write_text(
            "import AmbidextrousSofa.OtherSource\n" + "".join(sections)
        )
    out = "".join(f"import AmbidextrousSofa.OtherTables.{k}\n" for k in groups)
    out += (
        "\nnamespace AmbidextrousSofa.Radix\n\ndef otherGroups : List (List SourceOther) := ["
        + ", ".join(f"Coupling{k:03}.entries" for k in range(len(chunks)))
        + "]\n\n"
    )
    out += (
        "theorem otherGroups_valid : otherGroups.all (fun r => r.all SourceOther.check)=true := by\n  simp only [otherGroups,List.all_cons,List.all_nil,Bool.and_eq_true]\n  exact ⟨"
        + ", ".join(f"Coupling{k:03}.valid" for k in range(len(chunks)))
        + ",True.intro⟩\n"
    )
    out += f"theorem otherGroups_count : (otherGroups.map List.length).sum={len(rows)} := by decide +kernel\n"
    out += "\ntheorem other_rows_from_bodies {S s z} (group : List SourceOther) (t : SourceOther) (hg : group ∈ otherGroups) (ht : t ∈ group) (body : CaseBody S s t.middle t.exit z) :\n    (IntegerChecks.rows.get t.row).holds (fun i : Fin (columnCount body t.grid) => 100000*column body t.grid i.val) :=\n  t.realized body (List.all_eq_true.mp (List.all_eq_true.mp otherGroups_valid _ hg) _ ht)\n\nend AmbidextrousSofa.Radix\n"
    (folder.parent / "OtherTables.lean").write_text(out)


if __name__ == "__main__":
    export(Path(sys.argv[1]), Path(sys.argv[2]))
