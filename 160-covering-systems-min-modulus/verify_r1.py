"""Generate and verify all dyadic root constants, compile and run the certificate."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def make_bins():
    n = 128
    lo = [0, 0] + [(d**n).bit_length() - 1 for d in range(2, 101)]
    hi = [0, 0] + [(d**n - 1).bit_length() for d in range(2, 101)]
    lower, upper = [], []
    for r in range(n):
        target = 1 << (24 * n + r)
        a, b = 1 << 24, 2 << 24
        while a + 1 < b:
            h = (a + b) // 2
            if h**n <= target:
                a = h
            else:
                b = h
        assert a**n <= target < (a + 1) ** n
        lower.append(a)
        upper.append(a + (a**n < target))
    for d in range(1, 101):
        assert 2 ** lo[d] <= d**n <= 2 ** hi[d]
    return "".join(
        "constexpr uint64_t " + name + "[] = {" + ",".join(map(str, seq)) + "};\n"
        for name, seq in [
            ("shlo", lo),
            ("shhi", hi),
            ("levlo", lower),
            ("levhi", upper),
        ]
    )


def main():
    import os
    import tempfile

    sys.dont_write_bytecode = True
    from test_r1 import (
        native_fixture,
        test_fibres,
        test_credits,
        test_smooth_moments,
        test_kernel_and_tail,
        test_profiled_credit,
        test_joint_exclusion,
    )

    if (ROOT / "bins.h").read_text() != make_bins():
        raise ValueError("The supplied root table does not match exact integer powers")
    if __debug__ is False:
        raise RuntimeError("Run without -O so the exact regression checks execute")
    covers = test_fibres()
    test_credits()
    test_smooth_moments()
    test_kernel_and_tail()
    test_profiled_credit()
    test_joint_exclusion()
    print(
        f"Exact CRT tests passed on 1,728 assignments, including {covers} covers.",
        flush=True,
    )
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        binary = Path(folder) / "certify_r1"
        env = dict(os.environ, TMPDIR=folder)
        subprocess.run(
            [
                "clang++",
                "-std=c++17",
                "-O3",
                "-fsanitize=undefined,unsigned-integer-overflow",
                "-fno-sanitize-recover=all",
                "certify_r1.cpp",
                "-o",
                str(binary),
            ],
            cwd=ROOT,
            env=env,
            check=True,
        )
        native_fixture(binary)
        args = sys.argv[1:]
        result = subprocess.run(
            [str(binary), *args], cwd=ROOT, env=env, text=True, capture_output=True
        )
        print(result.stdout, end="")
        if result.stderr:
            print(result.stderr, file=sys.stderr, end="")
        if result.stdout.startswith("K "):
            tokens = result.stdout.splitlines()[0].split()
            row = {
                key: int(value)
                for key, value in zip(tokens[::2], tokens[1::2], strict=True)
            }
            numerator = (
                row["base"]
                + row["scalar"]
                - row["credit"]
                - row["extra"]
                - row["joint"]
                - row["late_joint"]
                + row["tail_reserve"]
            )
            assert numerator == row["total"]
            assert (result.returncode == 0) == (numerator < row["denominator"])
            if not args:
                assert (row["K"], numerator, row["denominator"]) == (
                    13810,
                    18012557666933475,
                    2**54,
                )
        return result.returncode


if __name__ == "__main__":
    sys.exit(main())
