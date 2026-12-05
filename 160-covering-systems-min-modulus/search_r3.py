"""Optional complete-objective schedule sweep. The certificate never calls this."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("binary", type=Path)
    arg.add_argument("input", type=Path)
    arg.add_argument("output", type=Path)
    arg.add_argument("K", type=int)
    arg.add_argument("first", type=int)
    arg.add_argument("last", type=int)
    arg.add_argument("step", type=int)
    arg.add_argument("--jobs", type=int, default=3)
    args = arg.parse_args()
    if args.output.exists() or not (1 <= args.jobs <= 18 and args.step > 0):
        arg.error("Choose a fresh output path, a positive step and 1 to 18 jobs.")
    exe = args.binary.resolve()
    rows = [tuple(map(int, s.split())) for s in args.input.read_text().splitlines()]
    selected = [i for i, (p, _) in enumerate(rows) if args.first <= p <= args.last]
    if not selected:
        arg.error("No schedule entries in this range. Use 0 for the far cap.")

    def content(raw):
        return "".join(f"{p} {a}\n" for p, a in raw)

    with tempfile.TemporaryDirectory(prefix=".search_r3.", dir=ROOT) as folder:

        def score(item):
            tag, trial = item
            file = Path(folder) / f"{tag}_r3.txt"
            file.write_text(content(trial))
            env = dict(os.environ, R3_SCHEDULE=str(file), TMPDIR=folder)
            r = subprocess.run(
                [exe, str(args.K)], cwd=ROOT, env=env, capture_output=True, text=True
            )
            if r.returncode not in (0, 1) or not r.stdout.startswith("K "):
                raise RuntimeError(r.stderr or r.stdout)
            parts = r.stdout.splitlines()[0].split()
            val = dict(zip(parts[::2], parts[1::2], strict=True))
            return int(val["total"]), trial

        initial, _ = score((0, rows))
        current = initial
        with ThreadPoolExecutor(args.jobs) as pool:
            for i in selected:
                p, a = rows[i]
                trials = []
                for b in sorted(
                    {max(0, a - args.step), min(5000, a + args.step)} - {a}
                ):
                    trial = rows.copy()
                    trial[i] = (p, b)
                    trials.append((b + 1, trial))
                if trials:
                    best, trial = min(pool.map(score, trials), key=lambda obj: obj[0])
                    if best < current:
                        current, rows = best, trial
        with args.output.open("x") as out:
            out.write(content(rows))
    print(initial, current)


if __name__ == "__main__":
    main()
