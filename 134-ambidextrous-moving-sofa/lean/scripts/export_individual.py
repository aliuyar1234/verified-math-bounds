"""Generate physical proofs of the individual orientation cases from the checked row catalog."""

from collections import defaultdict
from pathlib import Path
import gzip
import json
import re
import sys
from export_hinge_rows import analyze
from export_references import load_source


def table_index(base, family, prefix):
    index = {}
    for p in sorted((base / family).glob("Batch*.lean")):
        current = None
        for line in p.read_text().splitlines():
            if match := re.match(r"namespace AmbidextrousSofa.Radix.\w+?(\d+)$", line):
                current, slot = int(match[1]), 0
            elif match := re.match(r"\s*⟨(\d+),(\d+),(\d+),⟨(\d+),(\d+)⟩", line):
                rid, m, e, level, n = map(int, match.groups())
                index[rid, m, e, level, n] = f".{prefix} {current} {slot}"
                slot += 1
    return index


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def write(root, dest):
    cert = load_source(root)
    base = root / "lean" / "AmbidextrousSofa"
    stat = table_index(base, "PointTables", "point") | table_index(
        base, "OtherTables", "other"
    )
    areas = {
        int(rid): f".area {i}"
        for i, (rid, _, _) in enumerate(
            re.findall(
                r"⟨(\d+),(\d+),(\d+)⟩",
                (base / "ActiveAreaRows.lean")
                .read_text()
                .split("def verifiedAreaIndex")[0],
            )
        )
    }
    _, _, events = analyze(root)
    case_events = defaultdict(list)
    for ev in events:
        case_events[ev["case"]].append(ev)
    raw = json.load(gzip.open(root / "r2_proofs.json.gz", "rt"))["partial"]
    initial = []
    for c, s in cert.ANGLES * 2:
        lo, hi = s - c - c * s, s - c + c * s
        initial.append(
            (
                (100000 * (c * c + min(lo / 5, cert.MAX_Z * lo))).__floor__(),
                (100000 * (c * c + max(hi / 5, cert.MAX_Z * hi))).__ceil__(),
            )
        )
    dest.mkdir(exist_ok=True, parents=True)
    for case, steps in sorted(case_events.items()):
        m, e = map(int, case.split(","))
        state = initial.copy()
        head = f"import AmbidextrousSofa.RunEvent\n\nnamespace AmbidextrousSofa.Radix.Case{m}{e}\nopen MeasureTheory Slices\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\n\n"
        out = ["def s0 : Snapshot := []\n"]
        chain = []
        for i, ev in enumerate(steps):
            assert [state[k] for k in ev["keys"]] == list(map(tuple, ev["box"]))
            tag, lv, n, proof = raw[case][i]
            refs = {}
            for b in ev["static"]:
                refs[b] = areas[b] if b in areas else stat[b, m, e, lv, n]
            for b, j, *_ in ev["dynamic"]:
                refs[b] = f".hinge {j // 48} {j % 48}"
            mask = sum(1 << b for b in refs)
            out.append(
                f"def rows{i} : EventRows := ⟨⟨{lv},{n}⟩,\n  "
                + lean_list(refs.values())
                + f",\n  0x{mask:x}⟩\n"
            )
            out.append(
                f"theorem covers{i} : rows{i}.check {m} {e} s{i}=true := by decide +kernel\n"
            )
            k, stop = ev["fromIndex"], ev["toIndex"]
            if tag == "end":
                out.append(
                    f"theorem queries{i} : goodEnd {m} {e} rows{i} {k}=true := by decide +kernel\n"
                )
                chain.append(
                    f"  exact eventEnd b compact large rows{i} h{i} covers{i} {k} queries{i}"
                )
            else:
                out.append(
                    f"def ids{i} : List (Fin 9266) := "
                    + lean_list(range(k, stop))
                    + "\n"
                )
                for j, sg, v, _ in proof:
                    key = ev["keys"][j]
                    lo, hi = state[key]
                    state[key] = (max(lo, v), hi) if sg < 0 else (lo, min(hi, v))
                out.append(
                    f"def s{i + 1} : Snapshot := "
                    + lean_list(f"({a},{b})" for a, b in state)
                    + "\n"
                )
                out.append(
                    f"theorem queries{i} : ids{i}.all (goodCut {m} {e} rows{i})=true := by decide +kernel\n"
                )
                out.append(
                    f"theorem advance{i} : snapshotsAgree s{i} s{i + 1} (ids{i}.map (cutFrom {m} {e} rows{i}.grid))=true := by decide +kernel\n"
                )
                chain.append(
                    f"  have h{i + 1} := eventNext b compact large rows{i} h{i} covers{i} ids{i} queries{i} advance{i}"
                )
        out.append(
            f"theorem impossible {{S s z}} (b : CaseBody S s {m} {e} z) (compact : IsCompact S)\n    (large : ENNReal.ofReal screeningThreshold ≤ volume S) : False := by\n  have h0 : within (snapshotAt s0) (apertureValues s z) := empty_snapshot (finitePoseBody b.toFinitePoses) b.scale\n"
            + "\n".join(chain)
            + f"\n\nend AmbidextrousSofa.Radix.Case{m}{e}\n"
        )
        (dest / f"Case{m}{e}.lean").write_text(head + "\n".join(out))
    imports = "".join(
        f"import AmbidextrousSofa.Individuals.Case{m}{e}\n"
        for m in range(8)
        for e in range(8)
        if max(m, e) > 1
    )
    out = (
        imports
        + """
namespace AmbidextrousSofa
open Set MeasureTheory

/-- Only the four core orientation pairs can contain a body at the screening threshold. -/
theorem individual_orientation_cases {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) : m.val≤1 ∧ e.val≤1 := by
  fin_cases m <;> fin_cases e
"""
    )
    for m in range(8):
        for e in range(8):
            out += (
                "  · decide\n"
                if max(m, e) <= 1
                else f"  · exact (Radix.Case{m}{e}.impossible b compact large).elim\n"
            )
    out += "\nend AmbidextrousSofa\n"
    (dest.parent / "Individuals.lean").write_text(out)
    print(
        sum(map(len, case_events.values())),
        "physical events in",
        len(case_events),
        "orientation cases",
        flush=True,
    )


if __name__ == "__main__":
    write(Path(sys.argv[1]), Path(sys.argv[2]))
