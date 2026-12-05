"""Rebuild, test and check the integer R3 witness. Python standard library only."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
S = 2**54
DEFAULT_K = 13326
EXPECTED = {
    13278: 18030086113455900,
    13325: 18015344998984236,
    13326: 18014391553439327,
}


def run(argv):
    if not __debug__:
        raise RuntimeError("Run the exact assertions without -O.")
    from verify_r1 import make_bins
    from test_r1 import (
        native_fixture,
        test_fibres,
        test_credits,
        test_smooth_moments,
        test_kernel_and_tail,
        test_profiled_credit,
        test_joint_exclusion,
    )
    from test_r2 import (
        check_bridge,
        check_divisors_and_kernels,
        check_other_lemmas,
        check_prefix,
        check_new_distributions,
    )
    from test_r3 import check_crt, check_fixtures

    if len(argv) > 1:
        raise SystemExit(
            "usage: python3 -B verify_r3.py [K|--tests-only|--empty-prefix]"
        )
    tests_only = argv == ["--tests-only"]
    sparse = argv == ["--empty-prefix"]
    k = DEFAULT_K if not argv or tests_only or sparse else int(argv[0])
    if not 12000 <= k <= 13500:
        raise SystemExit("K must be between 12000 and 13500.")
    assert (ROOT / "bins.h").read_text() == make_bins()
    with tempfile.TemporaryDirectory(prefix=".check_r3.", dir=ROOT) as folder:
        env = {k: v for k, v in os.environ.items() if not k.startswith(("R2_", "R3_"))}
        env["TMPDIR"] = folder
        binary = Path(folder) / "checked_r3"
        source = "sparse_r3.cpp" if sparse else "certify_r3.cpp"
        subprocess.run(
            [
                "clang++",
                "-std=c++20",
                "-O3",
                "-fsanitize=undefined,unsigned-integer-overflow",
                "-fno-sanitize-recover=all",
                source,
                "-o",
                str(binary),
            ],
            cwd=ROOT,
            env=env,
            check=True,
        )
        if sparse:
            args = [binary, "13278", "23", str(ROOT / "schedule_r3.txt")]
            result = subprocess.run(
                args, cwd=ROOT, env=env, text=True, capture_output=True, check=True
            )
            data = result.stdout.split()
            r = dict(zip(data[::2], map(int, data[1::2]), strict=True))
            assert (
                r["denominator"] == S
                and r["total"] == r["finite"] + r["tail"]
                and r["total"] * 1000 < S
            )
            print(result.stdout, end="")
            return 0
        assert test_fibres() == 24
        for test in (
            test_credits,
            test_smooth_moments,
            test_kernel_and_tail,
            test_profiled_credit,
            test_joint_exclusion,
            check_bridge,
            check_other_lemmas,
        ):
            test()
        for test in (
            native_fixture,
            check_new_distributions,
            check_prefix,
            check_divisors_and_kernels,
            check_fixtures,
        ):
            test(binary)
        counts = check_crt()
        print(
            f"Exact CRT covers {counts} in 1728, 41472 and 331776 assignments. All rational/native checks passed.",
            flush=True,
        )
        if tests_only:
            return 0
        result = subprocess.run(
            [binary, str(k)], cwd=ROOT, env=env, text=True, capture_output=True
        )
        if result.stderr:
            print(result.stderr, file=sys.stderr, end="")
        if result.returncode not in (0, 1) or not result.stdout.startswith("K "):
            raise RuntimeError(f"Native certificate failed, exit {result.returncode}.")
        pieces = result.stdout.splitlines()[0].split()
        r = dict(zip(pieces[::2], map(int, pieces[1::2]), strict=True))
        assert r["K"] == k and r["denominator"] == S
        assert r["height_credit"] >= r["group_credit"] >= r["exit_only"] >= 0
        assert r["bell"] >= r["general_bell"] >= 0
        assert r["joint"] == max(r["bell"], r["core_bell"]) + r["height_credit"]
        assert r["stopping"] == r["floor23"] * max(0, r["base"] - r["joint"]) // S
        total = (
            r["base"]
            + r["scalar"]
            - r["excluded"]
            - r["joint"]
            - r["stopping"]
            + r["far"]
            + r["infinite"]
        )
        assert total == r["total"]
        assert (total < S) == (result.returncode == 0)
        if k in EXPECTED:
            assert total == EXPECTED[k]
        conclusion = (
            f"CERTIFIED minimum modulus at most {k - 1}"
            if total < S
            else "No certificate at this cutoff"
        )
        assert result.stdout.splitlines()[1:] == [conclusion]
        print(result.stdout, end="")
        return result.returncode


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
