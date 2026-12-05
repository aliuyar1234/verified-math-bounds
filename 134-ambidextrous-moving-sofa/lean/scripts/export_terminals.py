"""Reproduce the 110 terminal LPs while replaying the supplied R2 trees.

The declarations certify infeasibility of concrete rounded rows. This export
does not by itself establish the geometric provenance of a row or form bound.
"""

import gzip
import json

from export_pilots import ROOT, cert, terminal_source

OUT = ROOT / "lean/AmbidextrousSofa/Terminals"


def main():
    with gzip.open(ROOT / "r2_proofs.json.gz", "rt") as stream:
        data = json.load(stream)
    sources = []
    partial_case = ""
    core_leaves = 0

    class Model(cert.Model):
        def upper(self, rows, dual, objective=None):
            value = super().upper(rows, dual, objective)
            if objective is None and partial_case != "1,7":
                i, j = partial_case.split(",")
                sources.append(
                    terminal_source(
                        f"AmbidextrousSofa.Terminals.Case{i}{j}",
                        self,
                        rows,
                        dual,
                        cert.GRID,
                        value,
                    )
                )
            return value

    class Core(cert.Core):
        def upper(self, rows, dual, ob):
            nonlocal core_leaves
            value = super().upper(rows, dual, ob)
            if not ob:
                if core_leaves:
                    sources.append(
                        terminal_source(
                            f"AmbidextrousSofa.Terminals.Core{core_leaves:02d}",
                            self,
                            rows,
                            dual,
                            cert.G,
                            value,
                        )
                    )
                core_leaves += 1
            return value

    cert.Model = Model
    stats = [0, 0]
    for partial_case, tree in sorted(data["partial"].items()):
        cert.verify_vertical(tuple(map(int, partial_case.split(","))), tree, stats)
    model = Core(data["skip"], cert.T, data["core_grid"], cert.REFERENCE)
    leaves, duals = cert.verify_core(model, data["core"])
    assert (stats[0], leaves, core_leaves, stats[1] + duals, len(sources)) == (
        60,
        50,
        50,
        9266,
        108,
    )
    OUT.mkdir(exist_ok=True)
    groups = []
    for i in range(0, len(sources), 9):
        name = f"Group{i // 9:02d}"
        (OUT / f"{name}.lean").write_text(
            "import AmbidextrousSofa.IntegerDual\n\n" + "\n".join(sources[i : i + 9])
        )
        groups.append("import AmbidextrousSofa.Terminals." + name)
    imports = [
        "import AmbidextrousSofa.Pilots.Partial17",
        "import AmbidextrousSofa.Pilots.CoreLeftmost",
        *groups,
    ]
    (OUT.parent / "Terminals.lean").write_text("\n".join(imports) + "\n")
    print(f"{len(groups)} groups, 108 additional terminal systems, 2 existing pilots")


if __name__ == "__main__":
    main()
