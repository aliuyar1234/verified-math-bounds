"""Export R2 quadratic cells. Lean independently checks joins and inequalities."""

from argparse import ArgumentParser
from math import lcm
from pathlib import Path
import r2_cert

ROOT = Path(__file__).resolve().parent / "lean" / "SpencerDiscrepancy" / "Cells"
CHUNK = 128


def export(branch, profile, sample):
    final = (profile.end, 2 * profile.end * profile.s - profile.B, profile.s)
    scale = lcm(*(x.denominator for row in profile.pieces for x in row),
                *(x.denominator for x in (*final, profile.B, profile.V, profile.Z)))
    def integer(x):
        scaled = scale * x
        assert scaled.denominator == 1
        return str(scaled.numerator)
    def knot(point):
        return "⟨" + ", ".join(map(integer, point)) + "⟩"
    out = ROOT / branch
    out.mkdir(exist_ok=True, parents=True)
    ns = "SpencerDiscrepancy.Cells." + branch
    module = "SpencerDiscrepancy.Cells." + branch
    params = ", ".join(map(integer, (profile.B, profile.V, profile.Z)))
    (out / "Parameters.lean").write_text(
        f"import SpencerDiscrepancy.Cells.Checker\n\n/-! Common denominator and parameters for branch {branch}. -/\n\n"
        f"namespace {ns}\n\ndef params : Parameters := ⟨{scale}, {params}⟩\n\nend {ns}\n")
    points = [p[:3] for p in profile.pieces] + [final]
    modules = []
    for pos in range(0, len(profile.pieces), CHUNK):
        i = pos // CHUNK
        name = f"Block{i:03}"
        first, end = points[pos], points[min(pos + CHUNK, len(profile.pieces))]
        entries = [f"⟨{integer(cell[3])}, {knot(points[j+1])}⟩"
                   for j, cell in enumerate(profile.pieces[pos:pos+CHUNK], pos)]
        (out / f"{name}.lean").write_text(
            f"import {module}.Parameters\n\n/-! Quadratic cells {pos+1} through {pos+len(entries)}. -/\n\n"
            f"namespace {ns}.{name}\n\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0\n\n"
            f"def start : Knot := {knot(first)}\ndef stop : Knot := {knot(end)}\n\n"
            "def steps : List Step := [\n  " + ",\n  ".join(entries) + "]\n\n"
            "theorem certified : Chain params start stop steps := checkChain_sound (by decide)\n\n"
            f"theorem count : steps.length = {len(entries)} := by decide\n\n"
            f"end {ns}.{name}\n")
        modules.append(name)
        if sample:
            return
    def tree(names):
        if len(names) == 1:
            return names[0] + ".steps", names[0] + ".certified"
        k = len(names) // 2
        a, ha = tree(names[:k])
        b, hb = tree(names[k:])
        return f"({a} ++ {b})", f"(Chain.append {ha} {hb})"
    steps, proof = tree(modules)
    imports = "\n".join(f"import {module}.{m}" for m in modules)
    (ROOT / (branch + ".lean")).write_text(
        f"{imports}\n\n/-! Connected chain of all {len(profile.pieces)} quadratic cells for branch {branch}. -/\n\n"
        f"namespace {ns}\n\ndef steps : List Step := {steps}\n\n"
        f"theorem certified : Chain params {modules[0]}.start {modules[-1]}.stop steps :=\n  {proof}\n\n"
        f"theorem count : steps.length = {len(profile.pieces)} := by\n"
        "  simp only [steps, List.length_append, " + ", ".join(m + ".count" for m in modules) + "]\n\n"
        f"end {ns}\n")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args()
    export("A", r2_cert.leading(), args.sample)
    if not args.sample:
        export("B", r2_cert.finite(), False)
