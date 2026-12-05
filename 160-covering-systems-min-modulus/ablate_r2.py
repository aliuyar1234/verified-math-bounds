"""Reproduce the fixed-cutoff R1/R2 ablation using only local witnesses."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def original_caps():
    witness = dict(
        map(
            lambda line: tuple(map(int, line.split())),
            (ROOT / "schedule_candidate.txt").read_text().splitlines(),
        )
    )
    small = dict(
        zip((2, 3, 5, 7, 11, 13, 17, 19, 23), (0, 0, 0, 0, 8, 17, 48, 70, 100))
    )
    knots = [
        (23, 0),
        (29, 220),
        (37, 410),
        (47, 820),
        (73, 1510),
        (113, 2130),
        (179, 2600),
        (307, 3100),
        (503, 3280),
        (1009, 3570),
        (2017, 3830),
        (5003, 4090),
        (16001, 4180),
    ]
    rows = []
    for line in (ROOT / "schedule_r2.txt").read_text().splitlines():
        p = int(line.split()[0])
        if p in small:
            a = small[p]
        elif p <= 997:
            a = witness[p] * 104 // 100
        else:
            a = 4180
            for (q, lower), (r, upper) in zip(knots, knots[1:]):
                if p <= r:
                    a = lower + (upper - lower) * (p - q) // (r - q)
                    break
        rows.append(f"{p} {a}\n")
    return "".join(rows)


def run(binary, env):
    result = subprocess.run(
        [binary, "13278"], cwd=ROOT, env=env, text=True, capture_output=True
    )
    if result.returncode not in (0, 1) or not result.stdout.startswith("K "):
        raise RuntimeError(result.stderr or result.stdout)
    fields = result.stdout.splitlines()[0].split()
    return dict(zip(fields[::2], map(int, fields[1::2]), strict=True))


def main():
    if len(sys.argv) != 1:
        raise SystemExit("usage: python3 ablate_r2.py")
    with tempfile.TemporaryDirectory(prefix=".r2-ablate-", dir=ROOT) as folder:
        folder = Path(folder)
        env = {k: v for k, v in os.environ.items() if not k.startswith("R2_")}
        env["TMPDIR"] = str(folder)
        for version in (1, 2):
            stem = f"certify_r{version}"
            subprocess.run(
                [
                    "clang++",
                    "-std=c++20",
                    "-O3",
                    "-fsanitize=undefined,unsigned-integer-overflow",
                    "-fno-sanitize-recover=all",
                    f"{stem}.cpp",
                    "-o",
                    folder / stem,
                ],
                cwd=ROOT,
                env=env,
                check=True,
            )
        old_file = folder / "r1-caps.txt"
        old_file.write_text(original_caps())
        old = run(folder / "certify_r1", env)
        fixed = run(folder / "certify_r2", dict(env, R2_SCHEDULE=str(old_file)))
        final = run(folder / "certify_r2", env)
        changes = [
            ("initial_core", fixed["base"] - old["base"]),
            ("scalar", min(fixed["scalar"], fixed["scalar_integer"]) - old["scalar"]),
            (
                "exclusions",
                old["credit"]
                + old["extra"]
                - max(fixed["credit"] + fixed["extra"], fixed["unified"]),
            ),
            ("joint", old["joint"] + old["late_joint"] - fixed["best_joint"]),
            ("tail", fixed["tail_reserve"] - old["tail_reserve"]),
            ("schedule", final["total"] - fixed["total"]),
        ]
        total = old["total"]
        print("R1", total)
        for label, amount in changes:
            total += amount
            print(label, amount, total)
        if total != final["total"] or old["denominator"] != 2**54:
            raise RuntimeError("mass accounting mismatch")


if __name__ == "__main__":
    main()
