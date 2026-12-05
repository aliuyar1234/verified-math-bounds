"""Rebuild the Track 160 R2 witness, test the lemmas, and verify its mass."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
S = 2**54
DEFAULT_K = 13491
EXPECTED = 18014129569132945
RECORD_TEST_NUMERATOR = 18081258453698521


def main():
    if not __debug__:
        raise RuntimeError("The CRT checks require Python without -O.")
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

    if (ROOT / "bins.h").read_text() != make_bins():
        raise RuntimeError("The dyadic table disagrees with integer powers.")
    covers = test_fibres()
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
    print(
        f"Exact small CRT and algebra checks passed, including {covers} covers in 1728 assignments.",
        flush=True,
    )
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 verify_r2.py [minimum-cutoff | --tests-only]")
    tests_only = sys.argv[1:] == ["--tests-only"]
    k = DEFAULT_K if len(sys.argv) == 1 or tests_only else int(sys.argv[1])
    with tempfile.TemporaryDirectory(prefix=".r2-check-", dir=ROOT) as folder:
        env = {
            key: value for key, value in os.environ.items() if not key.startswith("R2_")
        }
        env["TMPDIR"] = folder
        binary = Path(folder) / "certify_r2"
        subprocess.run(
            [
                "clang++",
                "-std=c++20",
                "-O3",
                "-fsanitize=undefined,unsigned-integer-overflow",
                "-fno-sanitize-recover=all",
                "certify_r2.cpp",
                "-o",
                str(binary),
            ],
            cwd=ROOT,
            env=env,
            check=True,
        )
        native_fixture(binary)
        check_new_distributions(binary)
        check_prefix(binary)
        check_divisors_and_kernels(binary)
        print(
            "Sanitized native fixtures and exact support polynomials passed.",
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
            raise RuntimeError(
                f"Native certificate failed with exit status {result.returncode}."
            )
        fields = result.stdout.splitlines()[0].split()
        row = {
            key: int(value)
            for key, value in zip(fields[::2], fields[1::2], strict=True)
        }
        assert row["K"] == k and row["denominator"] == S
        joint = max(row["joint"] + row["late_joint"], row["bell"], row["core_bell"])
        assert joint == row["best_joint"]
        cost = (
            row["base"]
            + min(row["scalar"], row["scalar_integer"])
            - max(row["credit"] + row["extra"], row["unified"])
            - joint
            + row["tail_reserve"]
        )
        assert cost == row["total"] and (cost < S) == (result.returncode == 0)
        if row["tail_reserve"] != row["far"] + row["infinite"]:
            assert row["tail_reserve"] <= row["far"] + row["infinite"]
        if k == DEFAULT_K:
            assert cost == EXPECTED
        if k == 13278:
            assert cost == RECORD_TEST_NUMERATOR
        print(result.stdout, end="")
        return result.returncode


if __name__ == "__main__":
    sys.exit(main())
