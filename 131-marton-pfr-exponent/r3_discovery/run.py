"""Run an optional discovery experiment using its local candidate menus."""

import os
import runpy
import sys
from pathlib import Path

directory = Path(__file__).resolve().parent
commands = {p.stem[3:]: p for p in directory.glob("r3_*.py")}
if len(sys.argv) < 2 or sys.argv[1] not in commands:
    raise SystemExit("Available discovery commands: " + ", ".join(sorted(commands)))
script = commands[sys.argv[1]]
sys.argv = [str(script), *sys.argv[2:]]
os.chdir(directory)
sys.path.insert(0, str(directory.parent))
runpy.run_path(str(script), run_name="__main__")
