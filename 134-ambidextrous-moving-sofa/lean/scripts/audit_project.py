"""Check source ownership, compiled coverage, public axiom reports, and theorem dependencies."""

from collections import Counter
from pathlib import Path
import os
import re
import subprocess
import tempfile


PROJECT = Path(__file__).resolve().parents[1]
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|partial|ofReduceBool|trustCompiler)\b"
)
LEAN_TEST = """import AmbidextrousSofa
import Lean.Util.CollectAxioms
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut total : Nat := 0
  let mut used : Array Name := #[]
  for (n, ci) in env.constants do
    if let .thmInfo _ := ci then
      if let some idx := env.getModuleIdxFor? n then
        if Name.isPrefixOf `AmbidextrousSofa env.header.moduleNames[idx.toNat]! then
          total := total+1
          for dep in ← collectAxioms n do
            unless allowed.contains dep do throwError "Unexpected dependency {dep} in {n}"
            unless used.contains dep do used := used.push dep
  unless total>0 do throwError "No project theorems found"
  logInfo m!"Checked {total} first-party theorem declarations. Dependency union {used}."
"""


def scan():
    sources = []
    for dirname, directories, filenames in os.walk(PROJECT):
        if Path(dirname) == PROJECT:
            directories[:] = [name for name in directories if name != ".lake"]
        sources.extend(
            Path(dirname) / name for name in filenames if name.endswith(".lean")
        )
    matches = [
        f"{source.relative_to(PROJECT)}:{i}"
        for source in sources
        for i, line in enumerate(source.read_text().splitlines(), 1)
        if FORBIDDEN.search(line)
    ]
    if matches:
        raise ValueError(f"Forbidden source words at {matches}")
    compiled = PROJECT / ".lake/build/lib/lean"
    source_names = {p.relative_to(PROJECT).with_suffix("") for p in sources}
    object_names = {
        p.relative_to(compiled).with_suffix("") for p in compiled.rglob("*.olean")
    }
    if source_names != object_names:
        raise ValueError(f"Compilation mismatch {sorted(source_names ^ object_names)}")
    pub = (PROJECT / "AmbidextrousSofa/Verify.lean").read_text()
    theorems = Counter(re.findall(r"^theorem (\w+)", pub, re.M))
    reports = Counter(re.findall(r"^#print axioms (\w+)", pub, re.M))
    if theorems != reports:
        raise ValueError(
            "The public theorem declarations and their axiom reports differ"
        )
    print(
        f"{len(sources)} project sources and compiled modules, zero forbidden words, {len(theorems)} public reports.",
        flush=True,
    )
    deps = list((PROJECT / ".lake/packages").rglob("*.lean"))
    upstream = sum(bool(FORBIDDEN.search(p.read_text())) for p in deps)
    print(
        f"{upstream} of {len(deps)} upstream dependency sources match the word list.",
        flush=True,
    )


def main():
    scan()
    with tempfile.TemporaryDirectory() as tmp:
        audit = Path(tmp) / "Audit.lean"
        audit.write_text(LEAN_TEST)
        subprocess.run(
            [Path.home() / ".elan/bin/lake", "env", "lean", audit],
            check=True,
            cwd=PROJECT,
        )


if __name__ == "__main__":
    main()
