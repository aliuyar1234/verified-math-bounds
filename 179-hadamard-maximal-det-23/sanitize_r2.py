#!/usr/bin/env python3
"""Exercise all four compiled programs under runtime sanitizers on small runs.

This optional check repeats only the two calibrations, the four two-step
examples, the dense example and the order-23 threshold of 690 million.
It requires a compiler with the address and undefined-behavior runtimes.
"""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import monotonic_ns
from types import SimpleNamespace

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run without -O")

import verify_r2 as v
from parity_r2 import DENSE


def build(path):
    cc = os.environ.get("CXX") or shutil.which("clang++") or shutil.which("g++")
    if not cc:
        raise RuntimeError("Need C++20 with sanitizer support")
    env = dict(os.environ, TMPDIR=str(path), CLANG_MODULE_CACHE_PATH=str(path / "modules"))
    options = [
        cc,
        "-O2",
        "-std=c++20",
        "-pthread",
        "-fsanitize=address,undefined",
        "-fno-sanitize-recover=all",
        "-fno-omit-frame-pointer",
    ]
    if "clang" in str(cc):
        options.append("-Wno-unqualified-std-cast-call")
    print("OPTIONS", *options, flush=True)
    for name in ("columns_r2", "search_r2", "pairs_r2", "alternate_r2"):
        cmd = options + [name + ".cpp", "-o", str(path / name)]
        if name in ("pairs_r2", "alternate_r2"):
            if Path("/opt/homebrew/include/gmp.h").exists():
                cmd.extend(["-I/opt/homebrew/include", "-L/opt/homebrew/lib"])
            cmd.append("-lgmp")
        subprocess.run(cmd, check=True, env=env, cwd=v.ROOT)


def main():
    start = monotonic_ns()
    witnesses = {n: v.check_witness(n) for n in v.OPT}
    with tempfile.TemporaryDirectory(dir=v.ROOT, prefix=".sanitize-r2-") as work:
        path = Path(work)
        build(path)
        v.exact_calibrations(path, 1, witnesses)
        v.double_controls(path)
        dense = subprocess.check_output(
            [path / "columns_r2", "23"], cwd=v.ROOT, input=DENSE + "\n", text=True
        )
        assert dense.split() == ["1", "668860416", "span", "7806", "7806"]
        print("DENSE", dense.strip())
        cut = v.STAGE1
        raw = v.exhaust(path, 23, cut, "reverse", 1)
        a, b, _ = v.inspect(23, raw, cut, check_local=True, compare_types=True)
        assert len(a) == 226 and len(b) == 31
        direct = v.exhaust(path, 23, cut, "plain", 1)
        assert v.alternate_keys(23, direct) == a
        v.raw_controls(path, 23, direct, set())
        assert v.alternate_keys(23, v.exhaust(path, 23, cut, "sieve", 1)) == b
        fast = v.alternate_keys(23, v.exhaust(path, 23, cut, "fast", 1))
        assert len(fast) == 30
        v.audit_rank_omissions(direct, b, fast)
        args = SimpleNamespace(threads=1, worker_limit=None)
        for mode, keys in (("raw", a), ("local", b)):
            alternative = v.independent(path, cut, mode, args)
            assert v.alternate_keys(23, alternative) == keys
        other = v.independent(path, cut, "short", args)
        reduced = v.alternate_keys(23, other)
        assert reduced <= b
        v.audit_rank_omissions(direct, b, reduced, v.extended_obstruction)
    print("SANITIZER CHECKS PASS ms", (monotonic_ns() - start) // 10**6)


if __name__ == "__main__":
    main()
