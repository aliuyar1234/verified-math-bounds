"""Export the active bracket and secant rows from the individual orientation grids."""

from pathlib import Path
import gzip
import json
import sys
from export_point_rows import read_bank
from export_references import load_source


def analyze(root):
    cert = load_source(root)
    bank = read_bank(root)
    raw = json.load(gzip.open(root / "r2_proofs.json.gz", "rt"))
    unique = {}
    events = []
    ids = set()
    serial = 0
    for case, steps in sorted(raw["partial"].items()):
        m, e = map(int, case.split(","))
        grids = {}
        state = {}
        for ev, step in enumerate(steps):
            assert step[0] != "split"
            tag, level, n, proof = step
            if (level, n) not in grids:
                model = cert.Model(m, e, n, cert.PARTIAL_LEVELS[level])
                keys = [
                    48 * s + k for s, k in cert.vvkeys(m, e, cert.PARTIAL_LEVELS[level])
                ]
                grids[level, n] = model, keys, model.initial()
            model, keys, initial = grids[level, n]
            box = [state.get(key, iv) for key, iv in zip(keys, initial)]
            matrix = model.matrix(box)
            used = set()
            updates = [proof] if tag == "end" else [u[-1] for u in proof]
            for w in updates:
                used.update(w[::2])
            stat = []
            dyn = []
            for j in sorted(used):
                ts, r = matrix[j]
                rid = bank[r * cert.GRID, tuple(sorted(ts))]
                if j < model.static:
                    stat.append(rid)
                    continue
                if j < model.first_hinge:
                    k, bound = divmod(j - model.static, 2)
                    kind = ".lower" if bound else ".upper"
                else:
                    k, cell = divmod(j - model.first_hinge, n)
                    kind = f".cell {cell}"
                lo, hi = box[k]
                row = (rid, m, e, level, n, k, lo, hi, kind)
                number = unique.setdefault(row, len(unique))
                ids.add(rid)
                dyn.append((rid, number, keys[k], lo, hi))
            events.append(
                dict(
                    case=case,
                    event=ev,
                    tag=tag,
                    level=level,
                    n=n,
                    fromIndex=serial,
                    toIndex=serial + len(updates),
                    static=stat,
                    dynamic=dyn,
                    box=box,
                    keys=keys,
                )
            )
            serial += len(updates)
            if tag == "bound":
                for k, sign, b, _ in proof:
                    lo, hi = state.get(keys[k], box[k])
                    state[keys[k]] = (max(lo, b), hi) if sign < 0 else (lo, min(hi, b))
    return list(unique), ids, events


def export(root, folder):
    rows, ids, events = analyze(root)
    print(
        f"{len(rows)} distinct bracket-specific records, {len(ids)} distinct bank rows, {len(events)} events",
        flush=True,
    )
    folder.mkdir(exist_ok=True, parents=True)
    chunks = [rows[i : i + 48] for i in range(0, len(rows), 48)]
    groups = {}
    for k, chunk in enumerate(chunks):
        n = f"Hinge{k:03}"
        out = f"\nnamespace AmbidextrousSofa.Radix.{n}\n\ndef entries : List SourceHinge := [\n  "
        out += ",\n  ".join(
            f"⟨{b},{m},{e},⟨{level},{cells}⟩,⟨{angle},{lo},{hi}⟩,{kind}⟩"
            for b, m, e, level, cells, angle, lo, hi, kind in chunk
        )
        out += (
            "]\n\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\ntheorem valid : entries.all SourceHinge.check=true := by decide +kernel\n\nend AmbidextrousSofa.Radix."
            + n
            + "\n"
        )
        groups.setdefault(f"Batch{k // 8:02}", []).append(out)
    for k, sections in groups.items():
        (folder / f"{k}.lean").write_text(
            "import AmbidextrousSofa.HingeSource\n" + "".join(sections)
        )
    out = "".join(f"import AmbidextrousSofa.HingeTables.{k}\n" for k in groups)
    out += (
        "\nnamespace AmbidextrousSofa.Radix\n\ndef hingeGroups : List (List SourceHinge) := ["
        + ", ".join(f"Hinge{k:03}.entries" for k in range(len(chunks)))
        + "]\n\n"
    )
    out += (
        "set_option maxRecDepth 16384 in\ntheorem hingeGroups_valid : hingeGroups.all (fun r => r.all SourceHinge.check)=true := by\n  simp only [hingeGroups,List.all_cons,List.all_nil,Bool.and_eq_true]\n  exact ⟨"
        + ", ".join(f"Hinge{k:03}.valid" for k in range(len(chunks)))
        + ",True.intro⟩\n"
    )
    out += f"theorem hingeGroups_count : (hingeGroups.map List.length).sum={len(rows)} := by decide +kernel\n"
    out += "\ntheorem hinge_rows_from_bodies {S s z} (group : List SourceHinge) (t : SourceHinge) (hg : group ∈ hingeGroups) (ht : t ∈ group) (body : CaseBody S s t.middle t.exit z) (box : t.bracket.contains s z t.middle t.exit t.grid) :\n    (IntegerChecks.rows.get t.row).holds (fun i : Fin (columnCount body t.grid) => 100000*column body t.grid i.val) :=\n  t.realized body box (List.all_eq_true.mp (List.all_eq_true.mp hingeGroups_valid _ hg) _ ht)\n\nend AmbidextrousSofa.Radix\n"
    (folder.parent / "HingeTables.lean").write_text(out)


if __name__ == "__main__":
    export(Path(sys.argv[1]), Path(sys.argv[2]))
